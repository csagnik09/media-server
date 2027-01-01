#!/usr/bin/env python3
"""
Home media server: share a folder and play its movies and music in any browser.

    python3 media_server.py                      opens a control page in your browser
    python3 media_server.py --terminal           asks for the folder in the terminal instead
    python3 media_server.py --folder ~/Movies    terminal too, sharing this folder without asking
    python3 media_server.py --pin 482913         choose your own PIN
    python3 media_server.py --no-upload          people can watch and download only

Needs Python 3.7 or newer. Nothing else to install.
Optional: with ffmpeg installed, films and songs get pictures by themselves. Without it,
put a picture next to the film (Film.jpg) or in the folder (folder.jpg, poster.jpg, cover.jpg).
ffmpeg is also what lets you choose the audio language of a film in most browsers.
Use it on your home Wi-Fi. Do not open its port to the internet: traffic is plain HTTP.
"""
import argparse
import atexit
import hashlib
import hmac
import json
import mimetypes
import os
import re
import secrets
import shutil
import socket
import subprocess
import sys
import threading
import time
import webbrowser
from http.cookies import SimpleCookie
from http.server import BaseHTTPRequestHandler, HTTPServer
from socketserver import ThreadingMixIn
from urllib.parse import parse_qs, quote, unquote, urlsplit

CONFIG_FILE = os.path.join(os.path.expanduser("~"), ".media_server.json")
PROGRESS_FILE = os.path.join(os.path.expanduser("~"), ".media_server_progress.json")
THUMB_DIR = os.path.join(os.path.expanduser("~"), ".media_server_thumbs")
AUDIO_DIR = os.path.join(os.path.expanduser("~"), ".media_server_audio")
AUDIO_LIMIT = 20 * 1024 ** 3  # space for films prepared in another language: 20 GB
CHUNK = 256 * 1024
LIBRARY_SECONDS = 20          # how long to reuse the last scan of the folder
MAX_TRIES, LOCK_SECONDS = 5, 60

VIDEO = {".mp4": "video/mp4", ".m4v": "video/mp4", ".mov": "video/quicktime",
         ".webm": "video/webm", ".mkv": "video/x-matroska", ".avi": "video/x-msvideo",
         ".ogv": "video/ogg", ".wmv": "video/x-ms-wmv", ".flv": "video/x-flv",
         ".mpg": "video/mpeg", ".mpeg": "video/mpeg", ".3gp": "video/3gpp",
         ".ts": "video/mp2t"}
AUDIO = {".mp3": "audio/mpeg", ".m4a": "audio/mp4", ".aac": "audio/aac",
         ".flac": "audio/flac", ".wav": "audio/wav", ".ogg": "audio/ogg",
         ".oga": "audio/ogg", ".opus": "audio/ogg", ".wma": "audio/x-ms-wma"}
IMAGE = {".jpg": "image/jpeg", ".jpeg": "image/jpeg", ".png": "image/png",
         ".gif": "image/gif", ".webp": "image/webp", ".bmp": "image/bmp"}
SUBS = (".vtt", ".srt")
COVERS = ("folder.jpg", "poster.jpg", "cover.jpg", "folder.png", "poster.png", "cover.png")


def find_ffmpeg():
    for path in (shutil.which("ffmpeg"), "/opt/homebrew/bin/ffmpeg", "/usr/local/bin/ffmpeg"):
        if path and os.path.isfile(path):
            return path
    return None


FFMPEG = find_ffmpeg()
NO_WINDOW = getattr(subprocess, "CREATE_NO_WINDOW", 0)     # no black boxes popping up on Windows


def find_ffprobe():
    """ffprobe comes with ffmpeg and tells what is inside a film."""
    beside = FFMPEG and os.path.join(os.path.dirname(FFMPEG), "ffprobe" + os.path.splitext(FFMPEG)[1])
    return beside if beside and os.path.isfile(beside) else shutil.which("ffprobe")


FFPROBE = find_ffprobe()
LANGUAGES = {
    "asm": "Assamese", "ben": "Bengali", "bho": "Bhojpuri", "eng": "English", "guj": "Gujarati",
    "hin": "Hindi", "kan": "Kannada", "mal": "Malayalam", "mar": "Marathi", "nep": "Nepali",
    "ori": "Odia", "pan": "Punjabi", "san": "Sanskrit", "tam": "Tamil", "tel": "Telugu", "urd": "Urdu",
    "ara": "Arabic", "chi": "Chinese", "zho": "Chinese", "dut": "Dutch", "nld": "Dutch", "fre": "French",
    "fra": "French", "ger": "German", "deu": "German", "ind": "Indonesian", "ita": "Italian",
    "jpn": "Japanese", "kor": "Korean", "pol": "Polish", "por": "Portuguese", "rus": "Russian",
    "spa": "Spanish", "tha": "Thai", "tur": "Turkish", "vie": "Vietnamese"}


# ---------------------------------------------------------------- helpers

def kind_of(name):
    ext = os.path.splitext(name)[1].lower()
    if ext in VIDEO:
        return "video"
    if ext in AUDIO:
        return "audio"
    if ext in IMAGE:
        return "image"
    return "file"


def safe_path(root, rel):
    """Turn a path from the browser into a real path, or None if it leaves the folder."""
    parts = [p for p in rel.replace("\\", "/").split("/") if p]
    if any(p.startswith(".") or "\0" in p or (os.name == "nt" and ":" in p) for p in parts):
        return None
    full = os.path.realpath(os.path.join(root, *parts))
    try:
        inside = os.path.commonpath([root, full]) == root
    except ValueError:
        return None
    return full if inside else None


def entry(root, full, name, rel):
    """Describe one file or folder for the page, or None to leave it out."""
    if name.startswith(".") or name.endswith(".part") or safe_path(root, rel) is None:
        return None
    try:
        info = os.stat(full)
    except OSError:
        return None
    if os.path.isdir(full):
        return {"name": name, "path": rel, "kind": "folder"}
    return {"name": name, "path": rel, "kind": kind_of(name), "size": info.st_size,
            "added": int(info.st_mtime)}


def natural(item):
    """Sort folders first, and 'Episode 2' before 'Episode 10'."""
    pieces = re.split(r"(\d+)", item["name"].lower())
    return (item["kind"] != "folder",
            [(0, int(p), "") if p.isdecimal() else (1, 0, p) for p in pieces if p])


def sidecar(name, names):
    """The picture that belongs to a film or song: Film.jpg, or the folder's cover."""
    lower = {n.lower(): n for n in names}
    stem = os.path.splitext(name)[0].lower()
    for wanted in (stem + ".jpg", stem + ".jpeg", stem + ".png", stem + ".webp") + COVERS:
        if wanted in lower:
            return lower[wanted]
    return None


def add_extras(item, names):
    """Film.mp4 gets Film.srt, Film.en.srt and so on, and is told whether it has a picture."""
    if item["kind"] == "video":
        folder = item["path"][:-len(item["name"])]
        stem = os.path.splitext(item["name"])[0].lower() + "."
        item["subs"] = [folder + n for n in sorted(names)
                        if n.lower().startswith(stem) and n.lower().endswith(SUBS)]
    if item["kind"] == "image":
        item["art"] = bool(FFMPEG) or item["size"] < 4_000_000
    elif item["kind"] in ("video", "audio"):
        item["art"] = bool(FFMPEG) or sidecar(item["name"], names) is not None


def list_folder(root, rel):
    full = safe_path(root, rel)
    if not full or not os.path.isdir(full):
        return None
    rel = "/".join(p for p in rel.split("/") if p)
    names = os.listdir(full)
    items = []
    for name in names:
        item = entry(root, os.path.join(full, name), name, (rel + "/" + name).lstrip("/"))
        if item:
            items.append(item)
    for item in items:
        add_extras(item, names)
    return sorted(items, key=natural)


def scan(root):
    """Every video, song and picture in the shared folder, sorted folder by folder."""
    found = {"video": [], "audio": [], "image": []}
    for base, dirs, files in os.walk(root):
        dirs[:] = [d for d in dirs if not d.startswith(".")]
        dirs.sort(key=lambda d: natural({"name": d, "kind": "folder"}))
        here = []
        for name in files:
            if kind_of(name) != "file" and name.lower() not in COVERS:
                full = os.path.join(base, name)
                item = entry(root, full, name, os.path.relpath(full, root).replace(os.sep, "/"))
                if item:
                    add_extras(item, files)
                    here.append(item)
        film_names = {os.path.splitext(i["name"])[0] for i in here if i["kind"] != "image"}
        for item in sorted(here, key=natural):
            if item["kind"] == "image" and os.path.splitext(item["name"])[0] in film_names:
                continue                  # a film's own picture is not a photo
            found[item["kind"]].append(item)
    return found


class Library:
    """Remembers the last scan for a moment, so opening pages stays quick."""
    def __init__(self):
        self.lock, self.when, self.data = threading.Lock(), 0, None

    def get(self, root):
        with self.lock:
            if self.data is None or time.time() - self.when > LIBRARY_SECONDS:
                self.data, self.when = scan(root), time.time()
            return self.data

    def forget(self):
        self.when = 0


class Progress:
    """Where each film was stopped: {full path: [seconds, length, when]}. Shared by all devices.

    Full paths, because the shared folder can be a different one each time."""
    def __init__(self):
        self.lock, self.data = threading.Lock(), {}
        try:
            with open(PROGRESS_FILE, encoding="utf-8") as f:
                data = json.load(f)
            self.data = {k: v for k, v in data.items() if isinstance(v, list) and len(v) == 3}
        except (OSError, ValueError, AttributeError):
            pass

    def inside(self, root):
        """Positions for films in this folder, by their path within it."""
        start = os.path.join(root, "")
        with self.lock:
            return {k[len(start):].replace(os.sep, "/"): v
                    for k, v in self.data.items() if k.startswith(start)}

    def set(self, path, at, length):
        with self.lock:
            self.data.pop(path, None)
            if 0 < at < length:
                self.data[path] = [at, length, time.time()]
                while len(self.data) > 500:
                    self.data.pop(min(self.data, key=lambda k: self.data[k][2]))
            try:
                with open(PROGRESS_FILE + ".tmp", "w", encoding="utf-8") as f:
                    json.dump(self.data, f)
                os.replace(PROGRESS_FILE + ".tmp", PROGRESS_FILE)
            except OSError:
                pass


thumb_slots = threading.Semaphore(2)      # an old computer should not make 60 at once


def thumbnail(full):
    """Path of a small picture for this file, or None. Made once with ffmpeg, then kept."""
    folder, name = os.path.split(full)
    kind = kind_of(name)
    source = full
    if kind in ("video", "audio"):
        own = sidecar(name, os.listdir(folder))
        if own:
            source, kind = os.path.join(folder, own), "image"
    if not FFMPEG:
        return source if kind == "image" else None
    info = os.stat(source)
    key = "%s|%d|%d" % (source, info.st_mtime, info.st_size)
    target = os.path.join(THUMB_DIR, hashlib.sha256(key.encode("utf-8", "replace")).hexdigest() + ".jpg")
    with thumb_slots:
        if not os.path.exists(target):
            os.makedirs(THUMB_DIR, exist_ok=True)
            temp = "%s.%s.tmp.jpg" % (target, secrets.token_hex(4))
            # A minute into a film there is usually something to see; short clips start at 1 s or 0.
            for skip in (["60"], ["1"], ["0"]) if kind == "video" else ([],):
                command = [FFMPEG, "-v", "error", "-nostdin", "-y"] + (["-ss"] + skip if skip else [])
                command += ["-i", "file:" + source, "-an", "-frames:v", "1", "-vf",
                            "scale=480:-2:force_original_aspect_ratio=decrease", "-q:v", "4", temp]
                try:
                    subprocess.run(command, timeout=30, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                                   creationflags=NO_WINDOW)
                except (OSError, subprocess.TimeoutExpired):
                    break
                if os.path.exists(temp) and os.path.getsize(temp):
                    break
            if os.path.exists(temp):
                os.replace(temp, target)
            else:
                open(target, "wb").close()     # an empty file means: no picture, do not try again
    return target if os.path.getsize(target) else None


def look_inside(full):
    """What ffprobe says about a film: its video stream, its audio tracks and its length."""
    try:
        done = subprocess.run([FFPROBE, "-v", "error", "-show_streams", "-show_format", "-of", "json",
                               "file:" + full], timeout=30, stdin=subprocess.DEVNULL,
                              stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, creationflags=NO_WINDOW)
        data = json.loads(done.stdout.decode("utf-8", "replace"))
    except (OSError, ValueError, subprocess.TimeoutExpired):
        return None
    video, tracks, names = None, [], {}
    for stream in data.get("streams", []):
        tags = {k.lower(): v for k, v in stream.get("tags", {}).items()}
        if stream.get("codec_type") == "video" and video is None:
            if not stream.get("disposition", {}).get("attached_pic"):      # a cover picture is not the film
                video = {"index": stream["index"], "codec": stream.get("codec_name", "")}
        elif stream.get("codec_type") == "audio":
            code = tags.get("language", "").lower()
            name = LANGUAGES.get(code) or (code.upper() if code not in ("", "und") else "")
            title = tags.get("title", "").strip()
            if title and title.lower() != name.lower():
                name = name + " (" + title + ")" if name else title
            name = name or "Audio %d" % (len(tracks) + 1)
            names[name] = names.get(name, 0) + 1
            if names[name] > 1:
                name += " %d" % names[name]
            tracks.append({"index": stream["index"], "codec": stream.get("codec_name", ""), "name": name})
    try:
        length = float(data.get("format", {}).get("duration", 0))
    except ValueError:
        length = 0
    return {"video": video, "tracks": tracks, "length": length}


class Languages:
    """Makes a copy of a film that holds only the audio track you chose.

    Most browsers play the first track and cannot switch. The picture is copied as it is, so
    this is far quicker than converting the film. One copy is made at a time."""
    def __init__(self):
        self.lock, self.turn, self.jobs, self.running = threading.Lock(), threading.Lock(), {}, None
        atexit.register(self.stop)

    def target(self, full, film, track):
        info = os.stat(full)
        key = "%s|%d|%d|%d" % (full, info.st_mtime, info.st_size, track["index"])
        webm = film["video"]["codec"] == "vp8" or full.lower().endswith(".webm")
        return os.path.join(AUDIO_DIR, hashlib.sha256(key.encode("utf-8", "replace")).hexdigest()
                            + (".webm" if webm else ".mp4"))

    def prepare(self, full, index):
        """Start making the copy, or say how far it is. Ask again until it is ready."""
        film = look_inside(full) if FFPROBE and FFMPEG else None
        track = next((t for t in film["tracks"] if t["index"] == index), None) if film else None
        if not track or not film["video"]:
            return {"error": "The server could not read this film's audio tracks"}
        if film["video"]["codec"] not in ("h264", "hevc", "vp8", "vp9", "av1"):
            return {"error": "Browsers cannot play this film's type of video. Use the VLC button"}
        target = self.target(full, film, track)
        with self.lock:
            if os.path.exists(target):
                self.jobs.pop(target, None)
                os.utime(target)          # used just now, so it is the last to be cleared away
                return {"ready": os.path.basename(target)}
            job = self.jobs.get(target)
            if job and "error" in job:
                return self.jobs.pop(target)
            if not job:
                job = self.jobs[target] = {"percent": 0}
                threading.Thread(target=self.make, args=(full, film, track, target, job), daemon=True).start()
            return dict(job)

    def make(self, full, film, track, target, job):
        part = target + ".part"
        try:
            with self.turn:
                os.makedirs(AUDIO_DIR, mode=0o700, exist_ok=True)
                need = os.path.getsize(full)
                self.tidy(need)
                if shutil.disk_usage(AUDIO_DIR).free < need + 500 * 1024 * 1024:
                    job["error"] = "Not enough free space on the server to prepare this language"
                    return
                webm = target.endswith(".webm")
                keep = track["codec"] in (("opus", "vorbis") if webm else ("aac",))
                sound = ["copy"] if keep else ["libopus" if webm else "aac", "-b:a", "192k", "-ac", "2"]
                command = [FFMPEG, "-v", "error", "-nostdin", "-y", "-i", "file:" + full,
                           "-map", "0:%d" % film["video"]["index"], "-map", "0:%d" % track["index"],
                           "-c:v", "copy", "-c:a"] + sound + ["-map_chapters", "-1"]
                if film["video"]["codec"] == "hevc":
                    command += ["-tag:v", "hvc1"]                  # the name Apple devices expect
                command += ["-progress", "pipe:1", "-f", "webm" if webm else "mp4", "file:" + part]
                with subprocess.Popen(command, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                                      creationflags=NO_WINDOW) as run:
                    self.running = run
                    for line in run.stdout:
                        found = re.match(rb"out_time_ms=(\d+)", line)      # really microseconds
                        if found and film["length"]:
                            job["percent"] = min(99, int(int(found.group(1)) / 1e4 / film["length"]))
                self.running = None
                if run.returncode != 0:
                    job["error"] = "The server could not prepare this language. Use the VLC button"
                    return
                with self.lock:
                    os.replace(part, target)
                    self.jobs.pop(target, None)
        except OSError:
            job["error"] = "The server could not prepare this language"
        finally:
            if os.path.exists(part):
                try:
                    os.remove(part)
                except OSError:
                    pass

    def tidy(self, need):
        """Clear away unfinished copies, then the ones not used for longest, to stay within the limit."""
        copies = []
        for name in os.listdir(AUDIO_DIR):
            full = os.path.join(AUDIO_DIR, name)
            if name.endswith(".part"):
                os.remove(full)
            else:
                info = os.stat(full)
                copies.append((info.st_mtime, info.st_size, full))
        total = sum(c[1] for c in copies) + need
        for _, size, full in sorted(copies):
            if total <= AUDIO_LIMIT:
                break
            try:
                os.remove(full)
                total -= size
            except OSError:
                pass                      # Windows keeps a file that is being watched

    def stop(self):
        if self.running:
            self.running.kill()


def srt_to_vtt(data):
    # Only trust UTF-16 when the file says so: other text can decode as it and turn to nonsense.
    wide = data[:2] in (b"\xff\xfe", b"\xfe\xff")
    for encoding in ("utf-16",) if wide else ("utf-8-sig", "cp1252"):
        try:
            text = data.decode(encoding)
            break
        except UnicodeError:
            continue
    else:
        text = data.decode("utf-8", "replace")
    text = text.replace("\r\n", "\n").replace("\r", "\n")
    if text.lstrip().startswith("WEBVTT"):
        return text.encode("utf-8")
    text = re.sub(r"(\d\d:\d\d:\d\d),(\d{3})", r"\1.\2", text)
    return ("WEBVTT\n\n" + text).encode("utf-8")


# ---------------------------------------------------------------- web server

class Server(ThreadingMixIn, HTTPServer):
    daemon_threads = True
    allow_reuse_address = os.name != "nt"

    def __init__(self, *args):
        self.open_sockets = set()
        super().__init__(*args)

    def process_request(self, request, client_address):
        self.open_sockets.add(request)
        super().process_request(request, client_address)

    def shutdown_request(self, request):
        self.open_sockets.discard(request)
        super().shutdown_request(request)

    def stop(self):
        """Stop for good, including films that are playing right now."""
        self.shutdown()
        self.server_close()
        for sock in list(self.open_sockets):
            try:
                sock.shutdown(socket.SHUT_RDWR)
            except OSError:
                pass

    def handle_error(self, request, client_address):
        # Phones drop connections all the time when you skip around in a video.
        if not isinstance(sys.exc_info()[1], (ConnectionError, socket.timeout)):
            super().handle_error(request, client_address)


class Handler(BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"
    server_version = "MediaServer"
    sys_version = ""
    timeout = 120
    root = pin = token = ""
    uploads = True
    tries = {}
    seen = {}                             # address of each signed-in device: last time
    lock = threading.Lock()
    library = Library()
    progress = Progress()
    languages = Languages()

    def log_message(self, fmt, *args):
        pass

    # --- small replies

    def reply(self, status, body=b"", ctype="text/plain; charset=utf-8", headers=()):
        if isinstance(body, str):
            body = body.encode("utf-8")
        self.send_response(status)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-store")
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("Referrer-Policy", "no-referrer")
        for key, value in headers:
            self.send_header(key, value)
        self.end_headers()
        if self.command != "HEAD":
            self.wfile.write(body)

    def json(self, data, status=200, headers=()):
        self.reply(status, json.dumps(data), "application/json", headers)

    def refuse(self, status, message):
        self.close_connection = True      # the request body may be unread
        self.json({"error": message}, status, [("Connection", "close")])

    def signed_in(self, query):
        """The browser sends a cookie. VLC cannot, so its links carry ?key= instead."""
        given = query.get("key", [""])[0]
        if not given:
            try:
                cookie = SimpleCookie(self.headers.get("Cookie", ""))
                given = cookie["media_key"].value
            except Exception:
                return False
        ok = hmac.compare_digest(given.encode(), self.token.encode())
        if ok:
            self.seen[self.client_address[0]] = time.time()
        return ok

    # --- requests

    def do_HEAD(self):
        self.do_GET()

    def do_GET(self):
        url = urlsplit(self.path)
        path, query = unquote(url.path), parse_qs(url.query)
        if path == "/":
            return self.reply(200, PAGE, "text/html; charset=utf-8",
                              [("X-Frame-Options", "DENY")])
        if not self.signed_in(query):
            return self.json({"error": "Enter the PIN"}, 401)
        if path == "/api/list":
            try:
                items = list_folder(self.root, query.get("path", [""])[0])
            except OSError:
                return self.json({"error": "The server cannot open that folder"}, 403)
            if items is None:
                return self.json({"error": "That folder is not here any more"}, 404)
            return self.json({"items": items, "uploads": self.uploads})
        if path == "/api/library":
            data = dict(self.library.get(self.root))
            data.update(progress=self.progress.inside(self.root), uploads=self.uploads, key=self.token,
                        name=os.path.basename(self.root) or self.root)
            return self.json(data)
        if path.startswith("/thumb/"):
            return self.send_thumb(path[7:])
        if path.startswith("/file/"):
            return self.send_file(path[6:], "download" in query)
        if path == "/api/tracks":
            full = safe_path(self.root, query.get("path", [""])[0])
            if not full or not os.path.isfile(full):
                return self.json({"error": "Not found"}, 404)
            film = look_inside(full) if FFMPEG and FFPROBE else None
            return self.json({"tool": bool(FFMPEG and FFPROBE), "tracks": film["tracks"] if film else []})
        if path.startswith("/audio/"):
            if not re.match(r"^/audio/[0-9a-f]{64}\.(mp4|webm)$", path):
                return self.json({"error": "Not found"}, 404)
            return self.stream(os.path.join(AUDIO_DIR, path[7:]), False)
        if path.startswith("/subs/"):
            full = safe_path(self.root, path[6:])
            if not full or not full.lower().endswith(SUBS) or not os.path.isfile(full):
                return self.json({"error": "Not found"}, 404)
            with open(full, "rb") as f:
                return self.reply(200, srt_to_vtt(f.read(5_000_000)), "text/vtt; charset=utf-8")
        if path.startswith("/playlist/"):
            return self.playlist(path[10:])
        self.json({"error": "Not found"}, 404)

    def playlist(self, rel):
        """A tiny .m3u file, which computers open in VLC."""
        full = safe_path(self.root, rel)
        host = self.headers.get("Host", "")
        if not full or not os.path.isfile(full) or not re.match(r"^[\w.\-:\[\]]+$", host):
            return self.json({"error": "Not found"}, 404)
        name = re.sub(r"[\r\n]", " ", os.path.basename(full))
        body = "#EXTM3U\n#EXTINF:-1,%s\nhttp://%s/file/%s?key=%s\n" % (
            name, host, quote(rel), self.token)
        self.reply(200, body, "audio/x-mpegurl",
                   [("Content-Disposition", 'attachment; filename="play.m3u"')])

    def send_thumb(self, rel):
        full = safe_path(self.root, rel)
        if not full or kind_of(full) == "file" or not os.path.isfile(full):
            return self.json({"error": "Not found"}, 404)
        try:
            picture = thumbnail(full)
            if not picture:
                return self.json({"error": "No picture"}, 404)
            with open(picture, "rb") as f:
                body = f.read(20_000_000)
        except OSError:
            return self.json({"error": "No picture"}, 404)
        self.send_response(200)
        self.send_header("Content-Type", IMAGE.get(os.path.splitext(picture)[1].lower(), "image/jpeg"))
        self.send_header("Content-Length", str(len(body)))
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("Cache-Control", "private, max-age=86400")
        self.end_headers()
        if self.command != "HEAD":
            self.wfile.write(body)

    def send_file(self, rel, download):
        full = safe_path(self.root, rel)
        if not full or not os.path.isfile(full):
            return self.json({"error": "Not found"}, 404)
        self.stream(full, download)

    def stream(self, full, download):
        """Send a file, or the part of it that the browser asks for."""
        try:
            f = open(full, "rb")
        except OSError:
            return self.json({"error": "The server cannot open that file"}, 403)
        with f:
            size = os.fstat(f.fileno()).st_size
            start, end, status = 0, size - 1, 200
            # Byte ranges are what let you skip around in a film; iPhones insist on them.
            match = re.match(r"^bytes=(\d*)-(\d*)$", self.headers.get("Range", "").strip())
            if match and (match.group(1) or match.group(2)):
                first, last = match.groups()
                if first:
                    start = int(first)
                    end = min(int(last), size - 1) if last else size - 1
                else:
                    start = max(0, size - int(last))
                if start >= size or start > end:
                    return self.reply(416, headers=[("Content-Range", "bytes */%d" % size)])
                status = 206

            ext = os.path.splitext(full)[1].lower()
            ctype = VIDEO.get(ext) or AUDIO.get(ext) or IMAGE.get(ext)
            if not ctype:
                # Anything else downloads, so a shared web page can never run here.
                ctype = mimetypes.guess_type(full)[0] or "application/octet-stream"
                if ctype != "application/pdf":
                    download = True
            self.send_response(status)
            self.send_header("Content-Type", ctype)
            self.send_header("Accept-Ranges", "bytes")
            self.send_header("Content-Length", str(end - start + 1))
            self.send_header("X-Content-Type-Options", "nosniff")
            self.send_header("Cache-Control", "private, no-cache")
            if status == 206:
                self.send_header("Content-Range", "bytes %d-%d/%d" % (start, end, size))
            if download:
                self.send_header("Content-Disposition", "attachment; filename*=UTF-8''"
                                 + quote(os.path.basename(full), safe=""))
            self.end_headers()
            if self.command == "HEAD":
                return
            f.seek(start)
            left = end - start + 1
            try:
                while left > 0:
                    data = f.read(min(CHUNK, left))
                    if not data:
                        break
                    self.wfile.write(data)
                    left -= len(data)
            except (ConnectionError, socket.timeout):
                left = 1
            if left:
                self.close_connection = True

    def body(self, limit):
        """The JSON object sent with a request. Raises ValueError if it is not one."""
        length = int(self.headers.get("Content-Length", 0))
        if not 0 < length <= limit:
            raise ValueError
        data = json.loads(self.rfile.read(length).decode())
        if not isinstance(data, dict):
            raise ValueError
        return data

    def do_POST(self):
        path = urlsplit(self.path).path
        if path == "/api/progress":
            if not self.signed_in({}):
                return self.refuse(401, "Enter the PIN")
            try:
                data = self.body(20000)
                film, at, length = str(data["path"]), float(data["at"]), float(data["length"])
            except (ValueError, KeyError, TypeError):
                return self.refuse(400, "Bad request")
            full = safe_path(self.root, film)
            if not full or not os.path.isfile(full) or not (0 <= at < 1e7 and 0 <= length < 1e7):
                return self.refuse(400, "Bad request")
            self.progress.set(os.path.join(self.root, *[p for p in film.split("/") if p]), at, length)
            return self.json({"ok": True})
        if path == "/api/audio":
            if not self.signed_in({}):
                return self.refuse(401, "Enter the PIN")
            try:
                data = self.body(20000)
                full, index = safe_path(self.root, str(data["path"])), int(data["index"])
            except (ValueError, KeyError, TypeError, OverflowError):
                return self.refuse(400, "Bad request")
            if not full or not os.path.isfile(full):
                return self.refuse(404, "Not found")
            try:
                return self.json(self.languages.prepare(full, index))
            except OSError:
                return self.json({"error": "The server could not prepare this language"})
        if path != "/api/login":
            return self.refuse(404, "Not found")
        who, now = self.client_address[0], time.time()
        with self.lock:
            count, since = self.tries.get(who, (0, now))
            if now - since > LOCK_SECONDS:
                count = 0
            if count >= MAX_TRIES:
                return self.refuse(429, "Too many wrong tries. Wait a minute.")
            self.tries[who] = (count + 1, now)
        try:
            given = str(self.body(1000)["pin"])
        except (ValueError, KeyError, TypeError):
            return self.refuse(400, "Enter the PIN")
        if not hmac.compare_digest(given.strip().encode(), self.pin.encode()):
            return self.json({"error": "That PIN is not right"}, 403)
        with self.lock:
            self.tries.pop(who, None)
        self.json({"ok": True}, headers=[(
            "Set-Cookie", "media_key=%s; Path=/; Max-Age=31536000; HttpOnly; SameSite=Strict"
            % self.token)])

    def do_PUT(self):
        """Upload: PUT /upload/<folder>/<file name> with the file as the body."""
        url = urlsplit(self.path)
        path = unquote(url.path)
        if not path.startswith("/upload/"):
            return self.refuse(404, "Not found")
        if not self.signed_in({}):
            return self.refuse(401, "Enter the PIN")
        if not self.uploads:
            return self.refuse(403, "Uploads are turned off")
        folder_rel, _, name = path[8:].rpartition("/")
        name = re.sub(r'[\x00-\x1f<>:"|?*\\]', "_", name).strip(" .")
        folder = safe_path(self.root, folder_rel)
        if not name or not folder or not os.path.isdir(folder):
            return self.refuse(400, "That file cannot be saved here")
        try:
            length = int(self.headers["Content-Length"])
            if length < 0:
                raise ValueError
        except (TypeError, ValueError):
            return self.refuse(411, "The file size is missing")
        if length > shutil.disk_usage(folder).free - 200 * 1024 * 1024:
            return self.refuse(507, "Not enough space on the server")

        temp = os.path.join(folder, ".%s.part" % secrets.token_hex(8))
        try:
            with open(temp, "wb") as f:
                left = length
                while left:
                    data = self.rfile.read(min(CHUNK, left))
                    if not data:
                        raise ConnectionError
                    f.write(data)
                    left -= len(data)
            with self.lock:               # never overwrite: "a.mp3" becomes "a (1).mp3"
                stem, ext = os.path.splitext(name)
                target, n = os.path.join(folder, name), 0
                while os.path.exists(target):
                    n += 1
                    target = os.path.join(folder, "%s (%d)%s" % (stem, n, ext))
                os.rename(temp, target)
        except (ConnectionError, socket.timeout):
            self.close_connection = True
            return
        except OSError:
            return self.refuse(500, "The server could not save that file")
        finally:
            if os.path.exists(temp):
                os.remove(temp)
        self.library.forget()
        self.json({"saved": os.path.basename(target)})


# ---------------------------------------------------------------- the page

PAGE = r"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1, viewport-fit=cover">
<meta name="theme-color" content="#14201d">
<link rel="icon" href="data:,">
<title>Home media</title>
<style>
/* Written for old TV browsers too: no flex gap, inset, aspect-ratio or min(). */
:root{--bg:#14201d;--panel:#1d2c28;--raise:#29403a;--line:#304640;--text:#eef3ee;--soft:#a3b5ae;--hot:#f4b942;--ink:#1b1504;--bad:#ff9d8a}
*{box-sizing:border-box;-webkit-tap-highlight-color:transparent}
[hidden]{display:none!important}
html{font-size:16px}
html.tv{font-size:20px;font-size:1.45vw}
body{margin:0;background:var(--bg);color:var(--text);font:1rem/1.4 system-ui,-apple-system,"Segoe UI",Roboto,sans-serif;overflow:hidden}
button,input{font:inherit;color:inherit;margin:0}
button{cursor:pointer;background:none;border:0;padding:0}
a{color:inherit;text-decoration:none}
:focus{outline:none}
.keys :focus{outline:.2rem solid var(--hot);outline-offset:.15rem}
svg{width:1.5rem;height:1.5rem;fill:currentColor;flex:none;display:block}
.btn{background:var(--raise);border-radius:.6rem;padding:0 1rem;min-height:2.9rem;display:inline-flex;align-items:center;justify-content:center;white-space:nowrap;font-weight:600}
.btn svg{margin-right:.5rem}
.head .btn{margin:0 .6rem .5rem 0}
.box .btn+.btn{margin-left:.6rem}
.btn.main{background:var(--hot);color:var(--ink)}
.ic{width:3rem;height:3rem;display:flex;align-items:center;justify-content:center;flex:none;border-radius:50%}
.ic[disabled]{opacity:.3}
.cut{white-space:nowrap;overflow:hidden;text-overflow:ellipsis;min-width:0}
.field{background:var(--panel);border:1px solid var(--line);border-radius:.6rem;min-height:3rem;padding:0 1rem;width:100%}
.field::placeholder{color:var(--soft)}

/* sign in */
#login{height:100vh;overflow:auto;display:flex;padding:1.25rem}
#login form{width:20rem;max-width:100%;margin:auto}
#login h1{margin:0;font-size:1.8rem}
#login p{margin:.4rem 0 1rem;color:var(--soft)}
#pin{font-size:1.5rem;letter-spacing:.25em;text-align:center;margin-bottom:.8rem}
#login .main{width:100%}
#login #pinerror{color:var(--bad);min-height:1.4em;margin:.8rem 0 0}
#pad{display:grid;grid-template-columns:repeat(3,1fr);grid-gap:.5rem;margin-bottom:.8rem}
#pad button{background:var(--panel);border-radius:.6rem;min-height:3rem;font-size:1.3rem;font-weight:600}

/* frame: tabs under the thumb on phones, on the left everywhere else */
#app{height:100vh;height:100dvh;display:grid;grid-template:minmax(0,1fr) auto auto/minmax(0,1fr);grid-template-areas:"main" "music" "nav"}
#main{grid-area:main;overflow-y:auto;overflow-x:hidden;padding:1.1rem 1rem 2rem;-webkit-overflow-scrolling:touch;position:relative}
#nav{grid-area:nav;display:flex;background:var(--panel);border-top:1px solid var(--line);padding-bottom:0;padding-bottom:env(safe-area-inset-bottom)}
#nav button{flex:1;min-width:0;min-height:3.6rem;display:flex;flex-direction:column;align-items:center;justify-content:center;font-size:.75rem;color:var(--soft)}
#nav button.on{color:var(--hot);font-weight:650}
#nav #view{display:none}
@media(min-width:760px){
  #app{grid-template:minmax(0,1fr) auto/12.5rem minmax(0,1fr);grid-template-areas:"nav main" "nav music"}
  #main{padding:1.8rem 2rem 3rem}
  #nav{flex-direction:column;border-top:0;padding:1.6rem .8rem}
  #nav button{flex:none;flex-direction:row;justify-content:flex-start;min-height:3.1rem;font-size:1.05rem;padding:0 .9rem;border-radius:.6rem;margin-bottom:.3rem}
  #nav svg{margin-right:.85rem}
  #nav button.on{background:var(--raise)}
  #nav #view{display:flex;margin-top:auto;font-size:.95rem}
}
@media(hover:hover){#nav button:hover,.song:hover{background:var(--raise)}.tile:hover b{color:var(--hot)}}
.tv #main{padding:2.4rem 2.6rem 4rem}
.tv #nav{padding:2.4rem 1rem}

/* pages */
.head{display:flex;flex-wrap:wrap;align-items:center;margin-bottom:.4rem}
.head h1{flex:1 1 auto;margin:.2rem 1rem .5rem 0;font-size:1.7rem;line-height:1.2;overflow-wrap:anywhere}
.head>div{margin:.2rem 0 0}
h2{font-size:1.15rem;margin:1.5rem 0 .7rem;overflow-wrap:anywhere}
.head+h2{margin-top:.6rem}
#crumbs{color:var(--soft);margin-bottom:.2rem}
#crumbs button{color:var(--hot);min-height:2.6rem;padding:0 .2rem}
.grid{display:grid;grid-template-columns:repeat(2,minmax(0,1fr));grid-gap:1rem .8rem}
.grid.small{grid-template-columns:repeat(3,minmax(0,1fr))}
@media(min-width:560px){.grid{grid-template-columns:repeat(3,minmax(0,1fr))}.grid.small{grid-template-columns:repeat(4,minmax(0,1fr))}}
@media(min-width:1000px){.grid{grid-template-columns:repeat(4,minmax(0,1fr));grid-gap:1.4rem 1.2rem}.grid.small{grid-template-columns:repeat(6,minmax(0,1fr))}}
@media(min-width:1500px){.grid{grid-template-columns:repeat(5,minmax(0,1fr))}.grid.small{grid-template-columns:repeat(8,minmax(0,1fr))}}
.tv .grid{grid-template-columns:repeat(4,minmax(0,1fr));grid-gap:1.6rem 1.3rem}
.tv .grid.small{grid-template-columns:repeat(6,minmax(0,1fr))}
.tile{align-self:start;display:block;width:100%;text-align:left;border-radius:.6rem}
.pic{display:block;position:relative;padding-top:56.25%;background:var(--panel);border-radius:.6rem;overflow:hidden}
.small .pic{padding-top:100%}
.pic svg{position:absolute;left:50%;top:50%;width:2.4rem;height:2.4rem;margin:-1.2rem;color:#5e7d73}
.pic img{position:absolute;left:0;top:0;width:100%;height:100%;object-fit:cover}
.pic i{position:absolute;left:0;bottom:0;height:.3rem;background:var(--hot)}
.tile b{display:-webkit-box;-webkit-line-clamp:2;-webkit-box-orient:vertical;overflow:hidden;font-weight:600;margin-top:.45rem;overflow-wrap:anywhere;line-height:1.3}
.tile small,.song small{display:block;color:var(--soft);font-size:.85rem}
.keys .tile:focus{outline:0}
.keys .tile:focus .pic{box-shadow:0 0 0 .25rem var(--bg),0 0 0 .5rem var(--hot)}
.keys .tile:focus b{color:var(--hot)}
.tv .tile:focus .pic{transform:scale(1.04)}
.line{display:flex;align-items:center;border-bottom:1px solid var(--line)}
.song{flex:1;min-width:0;display:flex;align-items:center;text-align:left;min-height:3.5rem;padding:.4rem .5rem;border-radius:.4rem}
.song>span{min-width:0;overflow-wrap:anywhere}
.song>svg{margin-right:.9rem;color:var(--soft)}
.song.on,.song.on>svg{color:var(--hot)}
.song.on{font-weight:650}
.tv .get{display:none}
.get{color:var(--soft)}
.note{color:var(--soft);padding:1.5rem 0;max-width:34rem}
.more{margin-top:1.4rem}
#up{margin-bottom:.8rem;color:var(--soft)}
#up progress{width:100%;display:block;margin-top:.4rem}
#main.drop{box-shadow:inset 0 0 0 .25rem var(--hot)}

/* sliders */
input[type=range]{-webkit-appearance:none;appearance:none;width:100%;height:2rem;background:transparent;cursor:pointer;border-radius:.4rem}
input[type=range]::-webkit-slider-runnable-track{height:.35rem;border-radius:.2rem;background:linear-gradient(var(--hot),var(--hot)) 0/var(--p,0%) 100% no-repeat,rgba(255,255,255,.28)}
input[type=range]::-moz-range-track{height:.35rem;border-radius:.2rem;background:rgba(255,255,255,.28)}
input[type=range]::-moz-range-progress{height:.35rem;border-radius:.2rem;background:var(--hot)}
input[type=range]::-webkit-slider-thumb{-webkit-appearance:none;width:1.1rem;height:1.1rem;margin-top:-.375rem;border-radius:50%;background:var(--hot)}
input[type=range]::-moz-range-thumb{width:1.1rem;height:1.1rem;border:0;border-radius:50%;background:var(--hot)}
time{color:var(--soft);font-size:.9rem;white-space:nowrap;font-variant-numeric:tabular-nums}

/* music bar */
#music{grid-area:music;background:var(--panel);border-top:1px solid var(--line);padding:.5rem .8rem}
#music .top{display:flex;align-items:center}
#song{flex:1;font-weight:650;padding-left:.2rem}
#music .bot{display:flex;align-items:center}
#music .bot time{padding:0 .2rem}
#music input{margin:0 .6rem}
@media(min-width:760px){#music{padding:.6rem 2rem}}
.round{background:var(--hot);color:var(--ink)}

/* film and photo screen */
#cinema{position:fixed;left:0;top:0;right:0;bottom:0;background:#000;z-index:5}
#stage,#stage video,#stage img{position:absolute;left:0;top:0;width:100%;height:100%}
#stage video,#stage img{object-fit:contain}
#cinema.idle{cursor:none}
.over{position:absolute;left:0;right:0;transition:opacity .2s;padding:.7rem}
#cinema.idle .over{opacity:0;pointer-events:none}
#ctop{top:0;display:flex;align-items:center;background:linear-gradient(rgba(0,0,0,.8),transparent);padding-bottom:2rem;padding-top:.7rem;padding-top:calc(.7rem + env(safe-area-inset-top))}
#title{flex:1;font-weight:650;font-size:1.1rem;padding:0 .6rem}
#cbot{bottom:0;background:linear-gradient(transparent,rgba(0,0,0,.85));padding:2.5rem 1rem 1rem;padding-bottom:calc(1rem + env(safe-area-inset-bottom))}
#cbot time{color:var(--text)}
.seek{display:flex;align-items:center}
.seek input{margin:0 .8rem}
.keysrow{display:flex;align-items:center;justify-content:center;position:relative}
.keysrow .ic{margin:0 .3rem}
.keysrow .big{width:4rem;height:4rem}
.keysrow .big svg{width:2.2rem;height:2.2rem}
@media(max-width:480px){.keysrow{justify-content:space-between}.keysrow .ic{margin:0;width:2.7rem}.keysrow .big{width:3.6rem;height:3.6rem}}
#sound{display:none;align-items:center;width:9rem}
@media(min-width:760px) and (hover:hover){#sound{display:flex}}
.tv #sound{display:none}
.tv .over{padding-left:2.6rem;padding-right:2.6rem}
.tv #ctop{padding-top:1.8rem}.tv #cbot{padding:2.5rem 2.6rem 1.8rem}
#cinema:not(.idle) video::-webkit-media-text-track-container{transform:translateY(-8.5rem)}
video::cue{background:rgba(0,0,0,.6);color:#fff}
.tv video::cue{font-size:2.2rem}
.box{position:absolute;left:50%;top:50%;transform:translate(-50%,-50%);width:26rem;max-width:90%;background:var(--panel);border-radius:.8rem;padding:1.4rem;text-align:center;z-index:2}
.box p{margin:0 0 1rem;overflow-wrap:anywhere}
#langs{max-height:80%;overflow:auto}
#langs h2{margin:0 0 .8rem}
#langs .btn{display:flex;width:100%;margin:0 0 .5rem;min-height:3.1rem;white-space:normal;padding:.4rem 1rem}
#langs .btn.on{background:var(--hot);color:var(--ink)}
#toast{position:absolute;left:50%;top:5rem;transform:translateX(-50%);max-width:90%;background:var(--panel);border-radius:.6rem;padding:.6rem 1rem;text-align:center;z-index:1}
</style>
</head>
<body>
<main id="login" hidden>
  <form>
    <h1>Home media</h1>
    <p>Enter the PIN shown on the server's screen.</p>
    <input id="pin" class="field" autocomplete="off" autocapitalize="off" aria-label="PIN" required>
    <div id="pad" hidden></div>
    <button class="btn main" id="enter">Open</button>
    <p id="pinerror" role="alert"></p>
  </form>
</main>

<div id="app" hidden>
  <nav id="nav" aria-label="Sections"></nav>
  <main id="main"></main>
  <section id="music" aria-label="Music player" hidden>
    <div class="top">
      <div id="song" class="cut"></div>
      <button class="ic" id="prev" aria-label="Previous song"></button>
      <button class="ic round" id="mplay" aria-label="Play or pause"></button>
      <button class="ic" id="next" aria-label="Next song"></button>
      <button class="ic" id="stop" aria-label="Close music player"></button>
    </div>
    <div class="bot"><time id="mnow">0:00</time><input type="range" id="mseek" min="0" max="1000" value="0" aria-label="Position in song"><time id="mend">0:00</time></div>
    <audio id="audio" preload="metadata"></audio>
  </section>
</div>
<input id="files" type="file" multiple hidden>

<section id="cinema" role="dialog" aria-label="Player" hidden>
  <div id="stage"></div>
  <header class="over" id="ctop">
    <button class="ic" id="back" aria-label="Back"></button>
    <div id="title" class="cut"></div>
    <a class="btn" id="vlc">VLC</a>
    <a class="ic get" id="save" aria-label="Download"></a>
  </header>
  <div class="over" id="cbot">
    <div class="seek"><time id="fnow">0:00</time><input type="range" id="fseek" min="0" max="1000" value="0" aria-label="Position in film"><time id="fend">0:00</time></div>
    <div class="keysrow">
      <button class="ic" id="lang" aria-label="Audio language"></button>
      <button class="ic" id="subs" aria-label="Subtitles"></button>
      <button class="ic" id="rew" aria-label="Back 10 seconds"></button>
      <button class="ic big round" id="fplay" aria-label="Play or pause"></button>
      <button class="ic" id="fwd" aria-label="Forward 10 seconds"></button>
      <button class="ic" id="fnext" aria-label="Next video"></button>
      <button class="ic" id="full" aria-label="Full screen"></button>
      <div id="sound"><button class="ic" id="mute" aria-label="Mute"></button><input type="range" id="vol" min="0" max="100" value="100" aria-label="Volume"></div>
    </div>
  </div>
  <div id="toast" role="status" hidden></div>
  <div class="box" id="langs" role="dialog" aria-label="Audio language" hidden></div>
  <div class="box" id="trouble" role="alert" hidden></div>
  <div class="box" id="upnext" hidden><p id="uptext"></p><button class="btn main" id="upgo">Play now</button><button class="btn" id="upno">Cancel</button></div>
</section>

<script>
var $ = function(id){ return document.getElementById(id); };
var UA = navigator.userAgent, root = document.documentElement;
var LOCKED_TV = /Tizen|Web0S|webOS|NetCast|VIDAA|HbbTV/i.test(UA);          // no VLC on these
var IS_TV = LOCKED_TV || /Smart-?TV|Android TV|GoogleTV|Google TV|BRAVIA|AFT[A-Z]|CrKey|Large Screen/i.test(UA);
var PHONE = /Android|iPhone|iPad/i.test(UA) || (navigator.platform === 'MacIntel' && navigator.maxTouchPoints > 1);
var ICON = {
  home:'M12 3 2 12h3v9h5v-6h4v6h5v-9h3z', video:'M3 5h18v14H3zm7 3.5v7l6-3.5z',
  audio:'M9 4l11-2v13.5a3 3 0 1 1-2-2.8V6.4L11 7.7v10.8a3 3 0 1 1-2-2.8z',
  image:'M3 4h18v16H3zm3 13h12l-4-6-3 4-2-2z', folder:'M3 5h7l2 2h9v12H3z', file:'M5 2h9l5 5v15H5z',
  search:'M10 3a7 7 0 1 0 4.2 12.6L20 21.4 21.4 20l-5.8-5.8A7 7 0 0 0 10 3zm0 2a5 5 0 1 1 0 10 5 5 0 0 1 0-10z',
  tv:'M2 4h20v13H2zm2 2v9h16V6zm3 13h10v2H7z', play:'M7 4v16l13-8z', pause:'M6 4h4v16H6zm8 0h4v16h-4z',
  prev:'M6 5h2v14H6zM20 5v14L9 12z', next:'M16 5h2v14h-2zM4 5v14l11-7z',
  close:'M6.4 5 12 10.6 17.6 5 19 6.4 13.4 12l5.6 5.6-1.4 1.4-5.6-5.6L6.4 19 5 17.6l5.6-5.6L5 6.4z',
  back:'M20 11H7.8l5.6-5.6L12 4l-8 8 8 8 1.4-1.4L7.8 13H20z',
  get:'M11 3h2v9.2l3.3-3.3 1.4 1.4L12 16l-5.7-5.7 1.4-1.4 3.3 3.3zM4 18h16v2H4z',
  up:'M11 16h2V6.8l3.3 3.3 1.4-1.4L12 3 6.3 8.7l1.4 1.4L11 6.8zM4 18h16v2H4z',
  rew:'M12 5V1L6 6l6 5V7a6 6 0 1 1-6 6H4a8 8 0 1 0 8-8z', fwd:'M12 5V1l6 5-6 5V7a6 6 0 1 0 6 6h2a8 8 0 1 1-8-8z',
  lang:'M4 4h16v12H9l-5 4zM7 7.5v2h10v-2zm0 3.5v2h7v-2z',
  subs:'M2 4h20v14H8l-4 4v-4H2zm3 5v2h8V9zm10 0v2h4V9zM5 13v2h4v-2zm6 0v2h8v-2z',
  full:'M4 4h6v2H6v4H4zm10 0h6v6h-2V6h-4zM4 14h2v4h4v2H4zm14 0h2v6h-6v-2h4z',
  sound:'M3 9h4l5-5v16l-5-5H3zm11.5-1.5a6 6 0 0 1 0 9zm0-4a9.5 9.5 0 0 1 0 17v-2a7.5 7.5 0 0 0 0-13z',
  quiet:'M3 9h4l5-5v16l-5-5H3zm11.4.8 1.4-1.4 2.2 2.2 2.2-2.2 1.4 1.4-2.2 2.2 2.2 2.2-1.4 1.4-2.2-2.2-2.2 2.2-1.4-1.4 2.2-2.2z',
  shuffle:'M16 3l5 4-5 4V8h-2.5l-7 9H3v-2h2.5l7-9H16zM3 6h3.5l2.2 2.8-1.3 1.6L5.5 8H3zm13 7l5 4-5 4v-3h-3.5l-2.2-2.8 1.3-1.6 1.9 2.4H16z'};

/* ---------- small helpers ---------- */
function icon(k){
  var ns = 'http://www.w3.org/2000/svg', s = document.createElementNS(ns,'svg'), p = document.createElementNS(ns,'path');
  s.setAttribute('viewBox','0 0 24 24'); s.setAttribute('aria-hidden','true');
  p.setAttribute('fill-rule','evenodd'); p.setAttribute('d', ICON[k]); s.appendChild(p); return s;
}
function setIcon(b, k){ b.textContent = ''; b.appendChild(icon(k)); }
function el(tag, props){
  var n = Object.assign(document.createElement(tag), props || {});
  for (var i = 2; i < arguments.length; i++) if (arguments[i]) n.append(arguments[i]);
  return n;
}
function enc(p){ return p.split('/').map(encodeURIComponent).join('/'); }
function fileURL(p){ return '/file/' + enc(p); }
function dirOf(p){ return p.indexOf('/') < 0 ? '' : p.slice(0, p.lastIndexOf('/')); }
function nice(name){
  var n = name.replace(/\.[a-z0-9]{2,4}$/i, '');
  return (n.indexOf(' ') < 0 ? n.replace(/[._]+/g, ' ') : n).trim() || name;
}
function size(b){
  var u = ['B','KB','MB','GB','TB'], i = 0;
  while (b >= 1024 && i < 4) { b /= 1024; i++; }
  return (i > 1 && b < 100 ? b.toFixed(1) : Math.round(b)) + ' ' + u[i];
}
function clock(s){
  if (!isFinite(s)) return '0:00';
  s = Math.floor(s); var h = Math.floor(s/3600), m = Math.floor(s/60)%60, x = String(s%60).padStart(2,'0');
  return h ? h + ':' + String(m).padStart(2,'0') + ':' + x : m + ':' + x;
}
function count(n, word){ return n + ' ' + word + (n === 1 ? '' : 's'); }
var store = {
  get: function(k){ try { return localStorage.getItem(k); } catch(e) { return null; } },
  set: function(k, v){ try { localStorage.setItem(k, v); } catch(e) {} }
};
function api(url, opts){
  return fetch(url, Object.assign({credentials:'same-origin'}, opts || {})).catch(function(){
    throw new Error('Cannot reach the server. Check that it is running and you are on the same Wi-Fi.');
  }).then(function(r){
    return r.json().catch(function(){ return {}; }).then(function(d){
      if (r.status === 401) showLogin();
      if (!r.ok) throw Object.assign(new Error(d.error || 'Something went wrong'), {status:r.status});
      return d;
    });
  });
}

/* ---------- TV view ---------- */
var tv = false;
function setTV(on){
  tv = on; root.classList.toggle('tv', on); if (on) root.classList.add('keys');
  $('pad').hidden = !on;
}
setTV(store.get('tv') ? store.get('tv') === '1' : IS_TV);

/* ---------- sign in ---------- */
['1','2','3','4','5','6','7','8','9','Clear','0','⌫'].forEach(function(t){
  var b = el('button', {type:'button', textContent:t});
  if (t === '⌫') b.setAttribute('aria-label', 'Delete last');
  b.onclick = function(){
    var p = $('pin'); p.value = t === 'Clear' ? '' : t === '⌫' ? p.value.slice(0,-1) : p.value + t;
  };
  $('pad').append(b);
});
function showLogin(){
  $('app').hidden = true; $('login').hidden = false;
  (tv ? $('pad').firstChild : $('pin')).focus();
}
document.querySelector('#login form').onsubmit = function(e){
  e.preventDefault(); $('pinerror').textContent = '';
  api('/api/login', {method:'POST', body:JSON.stringify({pin:$('pin').value})}).then(function(){
    $('pin').value = ''; $('login').hidden = true; route();
  }).catch(function(err){ $('pinerror').textContent = err.message; $('pin').value = ''; if (!tv) $('pin').focus(); });
};

/* ---------- library and pages ---------- */
var lib = null, libTime = 0, ticket = 0, remember = {}, page = '', folder = '';
var TABS = [['home','Home'],['movies','Movies','video'],['music','Music','audio'],['photos','Photos','image'],['folders','Folders','folder'],['search','Search']];

function library(fresh){
  if (lib && !fresh && Date.now() - libTime < 60000) return Promise.resolve(lib);
  return api('/api/library').then(function(d){ lib = d; libTime = Date.now(); return d; });
}
function where(){
  var h = location.hash.replace(/^#\/?/, ''), i = h.indexOf('/'), p = '';
  var name = i < 0 ? h : h.slice(0, i);
  try { p = i < 0 ? '' : decodeURIComponent(h.slice(i + 1)); } catch(e) {}
  return [TABS.some(function(t){ return t[0] === name; }) ? name : 'home', p];
}
function goto_(name, path){ location.hash = '/' + name + (path ? '/' + enc(path) : ''); }

function route(){
  var w = where(), mine = ++ticket; page = w[0]; folder = w[1];
  library().then(function(){
    return page === 'folders' ? api('/api/list?path=' + encodeURIComponent(folder)) : null;
  }).then(function(d){
    if (mine !== ticket) return;
    show(function(m){ PAGES[page](m, d); });
  }).catch(function(err){
    if (err.status === 401 || mine !== ticket) return;
    show(function(m){ m.append(el('p', {className:'note', textContent:err.message}), button('Try again', null, route)); });
  });
}
function show(fill){
  $('login').hidden = true; $('app').hidden = false; drawNav();
  var m = $('main'); m.textContent = ''; m.scrollTop = 0; fill(m); mark(); lazy();
  var back = remember[location.hash], hit = null;
  if (back) each(m.querySelectorAll('[data-path]'), function(n){ if (!hit && n.dataset.path === back) hit = n; });
  if (hit) hit.scrollIntoView({block:'center'});
  if (hit ? !root.classList.contains('keys') : !tv || $('nav').contains(document.activeElement)) return;
  var target = hit || m.querySelector('.tile,.song,button,input'); focusOn(target);
  // Leaving full screen or going back can drop the highlight a moment later: put it back.
  [80, 400].forEach(function(ms){ setTimeout(function(){
    if (document.activeElement === document.body && m.contains(target)) focusOn(target); }, ms); });
}
function each(list, fn){ Array.prototype.forEach.call(list, fn); }
function drawNav(){
  var n = $('nav'), had = n.contains(document.activeElement); n.textContent = '';
  TABS.forEach(function(t){
    if (t[0] === 'photos' && lib && !lib.image.length) return;
    var b = el('button', {onclick:function(){ if (page === t[0] && !folder) route(); else goto_(t[0]); }}, icon(t[2] || t[0]), t[1]);
    if (t[0] === page) { b.className = 'on'; b.setAttribute('aria-current', 'page'); }
    n.append(b); if (had && t[0] === page) b.focus();
  });
  n.append(el('button', {id:'view', onclick:function(){ setTV(!tv); store.set('tv', tv ? '1' : '0'); route(); }}, icon('tv'), tv ? 'Normal view' : 'TV view'));
}
function button(text, ic, fn, main){ return el('button', {className:'btn' + (main ? ' main' : ''), onclick:fn}, ic && icon(ic), text); }
function head(m, title){
  var h = el('div', {className:'head'}, el('h1', {textContent:title})), box = null;
  for (var i = 2; i < arguments.length; i++) if (arguments[i]) { box = box || el('div'); box.append(arguments[i]); }
  if (box) h.append(box); m.append(h);
}
function note(m, text){ m.append(el('p', {className:'note', textContent:text})); }

/* tiles */
function tile(it, kind, title, sub, open, art, part){
  var pic = el('span', {className:'pic'}, icon(kind));
  if (art) pic.dataset.art = '/thumb/' + enc(art);
  if (part) { var bar = el('i'); bar.style.width = Math.min(100, part * 100) + '%'; pic.append(bar); }
  var b = el('button', {className:'tile', onclick:function(){ remember[location.hash] = it.path; open(); }}, pic,
    title && el('b', {textContent:title}), sub && el('small', {textContent:sub}));
  if (!title) b.setAttribute('aria-label', nice(it.name));
  b.dataset.path = it.path; return b;
}
function videoTile(it, list){
  var p = lib.progress[it.path];
  return tile(it, 'video', nice(it.name), p ? clock(p[1] - p[0]) + ' left' : size(it.size),
    function(){ openFilm(it, list); }, it.art && it.path, p && p[0] / p[1]);
}
function photoTile(it, list){ return tile(it, 'image', '', '', function(){ openPhoto(it, list); }, it.art && it.path); }
function albumTile(a){
  return tile({path:a.path, name:a.name}, 'audio', a.name, count(a.songs.length, 'song'), function(){ goto_('folders', a.path); }, a.art);
}
function grid(m, list, make, small){
  var g = el('div', {className:'grid' + (small ? ' small' : '')}), step = 60, at = 0; m.append(g);
  var more = button('Show more', null, function(){ var first = at; add(); lazy(); if (root.classList.contains('keys')) focusOn(g.children[first]); });
  more.classList.add('more');
  function add(){
    list.slice(at, at + step).forEach(function(i){ g.append(make(i, list)); }); at += step;
    if (at < list.length) m.insertBefore(more, g.nextSibling); else if (more.parentNode) more.remove();
  }
  // Coming back from a film far down the page: load enough to land on it again.
  var back = remember[location.hash], need = back ? list.findIndex(function(i){ return i.path === back; }) : 0;
  do add(); while (at <= need);
}
var watcher = 'IntersectionObserver' in window ? new IntersectionObserver(function(es){
  es.forEach(function(e){ if (e.isIntersecting) { watcher.unobserve(e.target); paint(e.target); } });
}, {rootMargin:'300px'}) : null;
function paint(pic){
  var img = el('img', {alt:'', src:pic.dataset.art}); img.onerror = function(){ img.remove(); };
  pic.insertBefore(img, pic.querySelector('i'));
}
function lazy(){
  if (watcher) watcher.disconnect();
  each($('main').querySelectorAll('.pic[data-art]'), function(p){ if (!p.querySelector('img')) watcher ? watcher.observe(p) : paint(p); });
}
function songs(m, list, showDir){
  list.forEach(function(it){
    var b = el('button', {className:'song', onclick:function(){ remember[location.hash] = it.path; queue = list.slice(); playSong(queue.indexOf(it)); }},
      icon('audio'), el('span', {textContent:nice(it.name)}, showDir && dirOf(it.path) && el('small', {textContent:dirOf(it.path)})));
    b.dataset.path = it.path; m.append(el('div', {className:'line'}, b, getLink(it)));
  });
}
function getLink(it){
  var a = el('a', {className:'ic get', href:fileURL(it.path) + '?download'}, icon('get'));
  a.setAttribute('aria-label', 'Download ' + it.name); return a;
}
function groups(list){
  var by = {}, out = [];
  list.forEach(function(i){ var d = dirOf(i.path); if (!by[d]) out.push(by[d] = {path:d, list:[]}); by[d].list.push(i); });
  return out;
}
function albums(list){
  return groups(list).map(function(g){
    var art = g.list.filter(function(s){ return s.art; })[0];
    return {path:g.path, name:g.path.split('/').pop() || lib.name, songs:g.list, art:art && art.path,
            added:Math.max.apply(null, g.list.slice(0, 500).map(function(s){ return s.added; }))};
  });
}
function newest(list, n){ return list.slice().sort(function(a, b){ return b.added - a.added; }).slice(0, n); }
function shuffled(list){
  var a = list.slice(); for (var i = a.length - 1; i > 0; i--) { var j = Math.floor(Math.random() * (i + 1)), t = a[i]; a[i] = a[j]; a[j] = t; } return a;
}
function playAll(list, mix){ return function(){ queue = mix ? shuffled(list) : list.slice(); playSong(0); }; }
function siblings(it){ return lib.video.filter(function(v){ return dirOf(v.path) === dirOf(it.path); }); }

var PAGES = {
  home: function(m){
    head(m, lib.name);
    var going = lib.video.filter(function(v){ return lib.progress[v.path]; })
      .sort(function(a, b){ return lib.progress[b.path][2] - lib.progress[a.path][2]; }).slice(0, 8);
    var one = function(i){ return videoTile(i, siblings(i)); };
    if (going.length) { m.append(el('h2', {textContent:'Continue watching'})); grid(m, going, one); }
    if (lib.video.length) { m.append(el('h2', {textContent:'New movies and videos'})); grid(m, newest(lib.video, 8), one); }
    if (lib.audio.length) { m.append(el('h2', {textContent:'New music'})); grid(m, newest(albums(lib.audio), 8), albumTile, true); }
    if (!lib.video.length && !lib.audio.length)
      note(m, 'No movies or music here yet. Copy some into the shared folder on the server' + (lib.uploads && !tv ? ', or open Folders and press Upload.' : '.'));
  },
  movies: function(m){
    head(m, 'Movies'); var gs = groups(lib.video);
    if (!gs.length) return note(m, 'No videos in the shared folder yet.');
    gs.forEach(function(g){
      if (gs.length > 1) m.append(el('h2', {textContent:g.path.replace(/\//g, ' / ') || lib.name}));
      grid(m, g.list, videoTile);
    });
  },
  music: function(m){
    var a = lib.audio;
    head(m, 'Music', a.length && button('Shuffle everything', 'shuffle', playAll(a, true), true));
    if (!a.length) return note(m, 'No music in the shared folder yet.');
    var al = albums(a); if (al.length === 1) songs(m, a); else grid(m, al, albumTile, true);
  },
  photos: function(m){ head(m, 'Photos'); grid(m, lib.image, photoTile, true); },
  folders: function(m, d){
    var parts = folder.split('/').filter(Boolean);
    if (parts.length) {
      var c = el('div', {id:'crumbs'});
      [lib.name].concat(parts.slice(0, -1)).forEach(function(n, i){
        if (i) c.append(' / '); c.append(el('button', {textContent:n, onclick:function(){ goto_('folders', parts.slice(0, i).join('/')); }}));
      });
      m.append(c);
    }
    function pick(k){ return d.items.filter(function(i){ return i.kind === k && !(k === 'image' && /^(cover|folder|poster)\.(jpg|png)$/i.test(i.name)); }); }
    var au = pick('audio');
    head(m, parts[parts.length - 1] || lib.name, au.length && button('Play all', 'play', playAll(au), true), au.length > 1 && button('Shuffle', 'shuffle', playAll(au, true)),
      d.uploads && !tv && button('Upload', 'up', function(){ $('files').click(); }));
    m.append(el('div', {id:'up', hidden:!upText, textContent:upText})); $('up').setAttribute('role', 'status');
    if (!d.items.length) note(m, 'This folder is empty.');
    if (pick('folder').length) grid(m, pick('folder'), function(i){ return tile(i, 'folder', i.name, '', function(){ goto_('folders', i.path); }); }, true);
    if (pick('video').length) { m.append(el('h2', {textContent:'Videos'})); grid(m, pick('video'), videoTile); }
    if (au.length) { m.append(el('h2', {textContent:'Songs'})); songs(m, au); }
    if (pick('image').length) { m.append(el('h2', {textContent:'Photos'})); grid(m, pick('image'), photoTile, true); }
    if (pick('file').length) {
      m.append(el('h2', {textContent:'Other files'}));
      pick('file').forEach(function(it){
        m.append(el('div', {className:'line'}, el('a', {className:'song', href:fileURL(it.path), target:'_blank', rel:'noopener'}, icon('file'),
          el('span', {textContent:it.name}, el('small', {textContent:size(it.size)}))), getLink(it)));
      });
    }
  },
  search: function(m){
    head(m, 'Search');
    var box = el('input', {type:'search', className:'field', placeholder:'Movie, song or photo name', value:lastSearch}), out = el('div'), t;
    box.setAttribute('aria-label', 'Search'); m.append(box, out);
    function run(){
      lastSearch = box.value; out.textContent = '';
      var words = box.value.toLowerCase().split(/\s+/).filter(Boolean); if (!words.length) return;
      function hits(k){ return lib[k].filter(function(i){ var p = i.path.toLowerCase(); return words.every(function(w){ return p.indexOf(w) >= 0; }); }); }
      var v = hits('video'), a = hits('audio').slice(0, 200), p = hits('image');
      if (v.length) { out.append(el('h2', {textContent:'Videos'})); grid(out, v, function(i){ return videoTile(i, siblings(i)); }); }
      if (a.length) { out.append(el('h2', {textContent:'Songs'})); songs(out, a, true); }
      if (p.length) { out.append(el('h2', {textContent:'Photos'})); grid(out, p, photoTile, true); }
      if (!v.length && !a.length && !p.length) note(out, 'Nothing matches “' + box.value.trim() + '”.');
      mark(); lazy();
    }
    box.oninput = function(){ clearTimeout(t); t = setTimeout(run, 200); };
    run(); if (!tv && !remember[location.hash]) box.focus();
  }
};
var lastSearch = '';

/* ---------- music ---------- */
var audio = $('audio'), queue = [], at = -1;
[['prev','prev'],['mplay','play'],['next','next'],['stop','close'],['back','back'],['save','get'],['lang','lang'],['subs','subs'],['rew','rew'],['fplay','play'],['fwd','fwd'],['fnext','next'],['full','full'],['mute','sound']]
  .forEach(function(p){ setIcon($(p[0]), p[1]); });
function setRange(r, now, len){
  var f = len ? now / len : 0; if (!r.held) r.value = f * 1000;
  r.style.setProperty('--p', f * 100 + '%');
}
function bindRange(r, media){
  r.oninput = function(){ r.held = true; r.style.setProperty('--p', r.value / 10 + '%'); };
  r.onchange = function(){ var m = media(); r.held = false; if (m && isFinite(m.duration)) m.currentTime = r.value / 1000 * m.duration; };
}
function playSong(i){
  if (i < 0 || i >= queue.length) return;
  at = i; var s = queue[i]; $('music').hidden = false; $('song').textContent = nice(s.name);
  audio.src = fileURL(s.path); var p = audio.play(); if (p) p.catch(function(){}); mark();
  if ('mediaSession' in navigator && window.MediaMetadata)
    navigator.mediaSession.metadata = new MediaMetadata({title:nice(s.name), album:dirOf(s.path).split('/').pop() || lib.name,
      artwork:s.art ? [{src:location.origin + '/thumb/' + enc(s.path)}] : []});
}
function mark(){
  var now = at >= 0 && queue[at] ? queue[at].path : null;
  each($('main').querySelectorAll('button.song'), function(b){ b.classList.toggle('on', b.dataset.path === now); });
  $('prev').disabled = at <= 0; $('next').disabled = at >= queue.length - 1;
}
function toggle(m){ if (m.paused) { var p = m.play(); if (p) p.catch(function(){}); } else m.pause(); }
bindRange($('mseek'), function(){ return audio; });
$('mplay').onclick = function(){ toggle(audio); };
$('prev').onclick = function(){ playSong(at - 1); };
$('next').onclick = function(){ playSong(at + 1); };
$('stop').onclick = function(){ at = -1; audio.pause(); audio.removeAttribute('src'); audio.load(); $('music').hidden = true; mark(); if (tv) enter('main'); };
audio.onplay = audio.onpause = function(){ setIcon($('mplay'), audio.paused ? 'play' : 'pause'); };
audio.ontimeupdate = function(){ setRange($('mseek'), audio.currentTime, audio.duration); $('mnow').textContent = clock(audio.currentTime); $('mend').textContent = clock(audio.duration); };
audio.onended = function(){ playSong(at + 1); };
audio.onerror = function(){ if (at >= 0) $('song').textContent = 'This device cannot play ' + queue[at].name; };
if ('mediaSession' in navigator) try {
  navigator.mediaSession.setActionHandler('previoustrack', function(){ playSong(at - 1); });
  navigator.mediaSession.setActionHandler('nexttrack', function(){ playSong(at + 1); });
} catch(e) {}

/* ---------- film and photo screen ---------- */
var film = null, shown = null, list_ = [], idle, sent = 0, count_, wasFull = false;
function openScreen(it, list){
  var isNew = $('cinema').hidden; audio.pause(); clearStage();
  shown = it; list_ = list; $('title').textContent = nice(it.name); $('save').href = fileURL(it.path) + '?download';
  $('cinema').hidden = false;
  if (isNew) { history.pushState({player:1}, ''); if (tv) fullscreen(true); }
}
function clearStage(){
  clearInterval(count_); $('upnext').hidden = $('trouble').hidden = $('langs').hidden = true; clearTimeout(asking); toast('');
  if (film) { tell(true); film.onerror = film.onpause = null; film.pause(); film.removeAttribute('src'); film.load(); film = null; }
  $('stage').textContent = '';
}
function openPhoto(it, list){
  openScreen(it, list); $('cbot').hidden = $('vlc').hidden = true;
  $('stage').append(el('img', {src:fileURL(it.path), alt:it.name})); wake(); $('back').focus();
}
function step(d){ var n = list_[list_.indexOf(shown) + d]; if (n) { remember[location.hash] = n.path; shown.kind === 'image' ? openPhoto(n, list_) : openFilm(n, list_); } }
function openFilm(it, list){
  openScreen(it, list); $('cbot').hidden = false; sent = 0;
  $('vlc').hidden = LOCKED_TV;
  $('vlc').href = PHONE ? 'vlc://' + location.origin + fileURL(it.path) + '?key=' + lib.key : '/playlist/' + enc(it.path);
  var v = film = el('video', {playsInline:true, preload:'metadata'}); v.setAttribute('playsinline', '');
  v.volume = $('vol').value / 100;
  (it.subs || []).forEach(function(s, i){ v.append(el('track', {kind:'subtitles', src:'/subs/' + enc(s), default:i === 0, label:String(i + 1)})); });
  $('subs').hidden = !(it.subs || []).length; $('fnext').hidden = !list_[list_.indexOf(it) + 1];
  $('full').hidden = tv; setRange($('fseek'), 0, 0); $('fnow').textContent = $('fend').textContent = '0:00';
  var from = lib.progress[it.path]; startAt = from ? from[0] : 0; version = null; tracks = null; $('lang').hidden = true;
  v.onloadedmetadata = function(){
    if (startAt && startAt < v.duration - (version ? 1 : 15)) v.currentTime = startAt;
    if (!v.videoWidth) return v.onerror(); findLanguages(v, it);
  };
  v.ontimeupdate = function(){
    setRange($('fseek'), v.currentTime, v.duration); $('fnow').textContent = clock(v.currentTime); $('fend').textContent = clock(v.duration);
    if (Math.abs(v.currentTime - sent) > 10) tell();
  };
  v.onplay = v.onpause = function(){ setIcon($('fplay'), v.paused ? 'play' : 'pause'); if (v.paused) tell(); wake(); };
  v.onended = ended; v.onerror = function(){ if (version) { toast('This device cannot play that version, so here is the original.', 6); useVersion(null); } else trouble(); };
  v.src = fileURL(it.path);
  $('stage').append(v); var p = v.play(); if (p) p.catch(function(){}); wake(); $('fplay').focus();
}
/* Audio language. Some browsers (Safari, some TVs) can switch tracks themselves. For the others the
   server makes a copy of the film with the chosen track; the film plays on until the copy is ready. */
var version = null, tracks = null, startAt = 0, asking = 0, toastTimer;
function toast(text, seconds){
  clearTimeout(toastTimer); $('toast').textContent = text; $('toast').hidden = !text;
  if (seconds) toastTimer = setTimeout(function(){ toast(''); }, seconds * 1000);
}
function favourite(it){ return 'language:' + dirOf(it.path); }          // remembered per folder, so a whole series follows
function findLanguages(v, it){
  if (tracks) return; tracks = [];
  var own = v.audioTracks, i, wanted = store.get(favourite(it));
  if (own && own.length > 1) {
    for (i = 0; i < own.length; i++) tracks.push({own:own[i], name:languageName(own[i], i)});
    $('lang').hidden = false; pickWanted(); return;
  }
  api('/api/tracks?path=' + encodeURIComponent(it.path)).then(function(d){
    if (film !== v) return;
    tracks = d.tracks;
    var silent = tracks.length === 1 && !/^(aac|mp3|opus|vorbis|flac|pcm.*)$/.test(tracks[0].codec);   // e.g. Dolby: often no sound
    $('lang').hidden = d.tool && tracks.length < 2 && !silent; noTool = !d.tool; if (tracks.length > 1) pickWanted();
  }).catch(function(){});
  function pickWanted(){ tracks.forEach(function(t){ if (wanted && t.name === wanted) { wanted = null; chooseLanguage(t); } }); }
}
var noTool = false;
function languageName(t, i){
  var name = ''; try { name = t.language && t.language !== 'und' ? new Intl.DisplayNames(['en'], {type:'language'}).of(t.language) : ''; } catch(e) { name = t.language; }
  name = name || t.label || 'Audio ' + (i + 1);
  return tracks.some(function(o){ return o.name === name; }) ? name + ' ' + (i + 1) : name;
}
function chooseLanguage(t){
  clearTimeout(asking); toast(''); closeLanguages();
  if (t && t.own) {
    tracks.forEach(function(o){ o.own.enabled = o === t; }); store.set(favourite(shown), t.name); return;
  }
  store.set(favourite(shown), t ? t.name : '');
  if (!t) { if (version) useVersion(null); return; }
  if (version && version.name === t.name) return;
  var v = film, it = shown;
  (function ask(){
    api('/api/audio', {method:'POST', body:JSON.stringify({path:it.path, index:t.index})}).then(function(d){
      if (film !== v) return;
      if (d.error) return toast(d.error + '.', 8);
      if (d.ready) { toast(t.name, 3); return useVersion({name:t.name, url:'/audio/' + d.ready}); }
      toast('Preparing ' + t.name + ': ' + d.percent + '%. Keep watching, it will switch by itself.'); asking = setTimeout(ask, 1000);
    }).catch(function(e){ if (film === v) toast(e.message, 8); });
  })();
}
function useVersion(next){          // change the file under the player, and carry on at the same moment
  var v = film, was = v.paused && !v.error && !v.ended, modes = [], i;
  for (i = 0; i < v.textTracks.length; i++) modes.push(v.textTracks[i].mode);
  startAt = v.currentTime || startAt; version = next; v.src = next ? next.url : fileURL(shown.path);
  v.addEventListener('loadeddata', function back(){
    v.removeEventListener('loadeddata', back); modes.forEach(function(m, n){ v.textTracks[n].mode = m; });
  });
  if (!was) { var p = v.play(); if (p) p.catch(function(){}); }
}
function openLanguages(){
  var box = $('langs'), native = tracks && tracks[0] && tracks[0].own; box.textContent = '';
  box.append(el('h2', {textContent:'Audio language'}));
  function row(text, on, t){ var b = el('button', {className:'btn' + (on ? ' on' : ''), textContent:text, onclick:function(){ chooseLanguage(t); $('lang').focus(); }}); if (on) b.setAttribute('aria-current', 'true'); box.append(b); }
  if (noTool) box.append(el('p', {textContent:'To choose a language here, install ffmpeg on the server computer and restart the server.' + (LOCKED_TV ? '' : ' The VLC button at the top also lets you choose.')}));
  else {
    if (!native) row('Original', !version, null);
    tracks.forEach(function(t){ row(t.name, native ? t.own.enabled : version && version.name === t.name, t); });
  }
  box.append(el('button', {className:'btn', textContent:'Close', onclick:function(){ closeLanguages(); $('lang').focus(); }}));
  box.hidden = false; wake(); (box.querySelector('.on') || box.querySelector('button')).focus();
}
function closeLanguages(){ $('langs').hidden = true; wake(); }
$('lang').onclick = openLanguages;
function tell(leaving){          // remember the position on the server, for every device
  if (!film || !shown || !isFinite(film.duration) || !film.currentTime) return;
  var now = film.currentTime, len = film.duration, keep = now > 20 && now < len - Math.min(60, len * .05); sent = now;
  if (keep) lib.progress[shown.path] = [now, len, Date.now() / 1000]; else delete lib.progress[shown.path];
  api('/api/progress', {method:'POST', keepalive:!!leaving, body:JSON.stringify({path:shown.path, at:keep ? now : 0, length:len})}).catch(function(){});
}
function trouble(){
  $('trouble').textContent = LOCKED_TV ? 'This TV cannot play this type of video. An MP4 copy of it should work.'
    : 'This browser cannot play this type of video. Press VLC at the top to watch it in the free VLC app.';
  $('trouble').hidden = false; wake(); (LOCKED_TV ? $('back') : $('vlc')).focus();
}
function ended(){
  tell(); closeLanguages(); var n = list_[list_.indexOf(shown) + 1], s = 8; if (!n) return;
  function text(){ $('uptext').textContent = 'Next: ' + nice(n.name) + ' in ' + s; }
  text(); $('upnext').hidden = false; $('upgo').focus(); clearInterval(count_);
  count_ = setInterval(function(){ if (--s < 1) step(1); else text(); }, 1000);
}
$('upgo').onclick = function(){ step(1); };
$('upno').onclick = function(){ clearInterval(count_); $('upnext').hidden = true; $('fplay').focus(); };
function closeCinema(){
  if ($('cinema').hidden) return;
  clearStage(); $('cinema').hidden = true; clearTimeout(idle); fullscreen(false); shown = null; route();
}
function leave(){ if (history.state && history.state.player) history.back(); else closeCinema(); }
function inFull(){ return document.fullscreenElement || document.webkitFullscreenElement; }
function fullscreen(on){
  try {
    var c = $('cinema'), p;
    if (on) {
      if (c.requestFullscreen) p = c.requestFullscreen(); else if (c.webkitRequestFullscreen) c.webkitRequestFullscreen();
      else if (film && film.webkitEnterFullscreen) film.webkitEnterFullscreen();
      if (p) p.then(function(){ return PHONE && !tv && film && film.videoWidth > film.videoHeight && screen.orientation.lock('landscape'); }).catch(function(){});
    } else if (inFull()) { p = document.exitFullscreen ? document.exitFullscreen() : document.webkitExitFullscreen(); if (p) p.catch(function(){}); }
  } catch(e) {}
}
document.addEventListener('fullscreenchange', function(){
  if (inFull()) wasFull = true; else if (wasFull) { wasFull = false; if (tv && !$('cinema').hidden) leave(); }
});
function wake(){
  $('cinema').classList.remove('idle'); clearTimeout(idle);
  idle = setTimeout(function(){
    if (shown && (!film || !film.paused) && $('trouble').hidden && $('upnext').hidden && $('langs').hidden && !$('fseek').held) $('cinema').classList.add('idle');
  }, 3500);
}
function jump(s){ if (film && isFinite(film.duration)) { film.currentTime = Math.max(0, Math.min(film.duration - 1, film.currentTime + s)); wake(); } }
bindRange($('fseek'), function(){ return film; });
$('back').onclick = leave;
$('fplay').onclick = function(){ if (film) toggle(film); };
$('rew').onclick = function(){ jump(-10); };
$('fwd').onclick = function(){ jump(10); };
$('fnext').onclick = function(){ step(1); };
$('full').onclick = function(){ fullscreen(!inFull()); };
$('subs').onclick = function(){          // off, first, second, ... off
  var t = film.textTracks, on = -1, i; for (i = 0; i < t.length; i++) if (t[i].mode === 'showing') on = i;
  for (i = 0; i < t.length; i++) t[i].mode = i === on + 1 ? 'showing' : 'disabled';
  $('subs').style.opacity = on + 1 < t.length ? 1 : .5;
};
$('mute').onclick = function(){ if (film) { film.muted = !film.muted; setIcon($('mute'), film.muted ? 'quiet' : 'sound'); } };
$('vol').style.setProperty('--p', '100%');
$('vol').oninput = function(){ this.style.setProperty('--p', this.value + '%'); if (film) { film.volume = this.value / 100; film.muted = false; setIcon($('mute'), 'sound'); } };
var touchX = null, touched = 0;
$('cinema').addEventListener('mousemove', function(){ if (Date.now() - touched > 800) wake(); });
$('stage').addEventListener('touchstart', function(e){ touched = Date.now(); touchX = e.touches.length === 1 ? e.touches[0].clientX : null; });
$('stage').addEventListener('touchend', function(e){
  touched = Date.now(); if (touchX === null) return; var d = e.changedTouches[0].clientX - touchX;
  if (shown && shown.kind === 'image' && Math.abs(d) > 50) step(d < 0 ? 1 : -1);
});
$('stage').onclick = function(){          // a tap shows or hides the buttons; a mouse click pauses
  if (!$('langs').hidden) closeLanguages();
  else if (Date.now() - touched < 800) { if ($('cinema').classList.contains('idle')) wake(); else $('cinema').classList.add('idle'); }
  else if (film) toggle(film);
};
$('stage').ondblclick = function(){ if (Date.now() - touched > 800 && !tv) fullscreen(!inFull()); };

/* ---------- remote control and keyboard ---------- */
function focusOn(n){ if (!n) return false; n.focus(); try { n.scrollIntoView({block:'center', inline:'nearest'}); } catch(e) {} return true; }
function reachable(box){
  return Array.prototype.filter.call(box.querySelectorAll('button,a[href],input'), function(n){
    if (n.disabled) return false; var r = n.getBoundingClientRect(); return r.width > 0 && r.height > 0; });
}
function nearest(box, dir){
  var from = document.activeElement.getBoundingClientRect(), best = null, low = Infinity;
  reachable(box).forEach(function(n){
    if (n === document.activeElement) return;
    var r = n.getBoundingClientRect(), side = dir === 'left' || dir === 'right';
    var ahead = dir === 'left' ? from.left - r.right : dir === 'right' ? r.left - from.right : dir === 'up' ? from.top - r.bottom : r.top - from.bottom;
    if (ahead < -4) return;
    var gap = side ? Math.max(0, r.top - from.bottom, from.top - r.bottom) : Math.max(0, r.left - from.right, from.left - r.right);
    if (side && gap > 0) return;
    var off = side ? Math.abs((r.top + r.bottom) - (from.top + from.bottom)) / 2 : Math.abs(r.left - from.left);
    var score = ahead + gap * 2 + off * .1; if (score < low) { low = score; best = n; }
  });
  return best;
}
var lastMain = null;
function enter(part){
  if (part === 'music') return !$('music').hidden && focusOn($('mplay'));
  if (part === 'nav') return focusOn($('nav').querySelector('.on') || $('nav').firstChild);
  if (lastMain && $('main').contains(lastMain)) return focusOn(lastMain);
  return focusOn($('main').querySelector('.tile,.song') || reachable($('main'))[0]);
}
function move(dir){
  var a = document.activeElement, part = ['main','music','nav'].filter(function(p){ return $(p).contains(a); })[0];
  if (!$('login').hidden) return focusOn(a === document.body ? $('pin') : nearest($('login'), dir));
  if (!$('cinema').hidden) return $('cinema').contains(a) ? focusOn(nearest(!$('langs').hidden ? $('langs') : $('upnext').hidden ? $('cinema') : $('upnext'), dir)) : $('back').focus();
  if (!part) return enter('main');
  if (part === 'main') lastMain = a;
  var n = nearest($(part), dir); if (n) return focusOn(n);
  var wide = innerWidth >= 760;
  if (part === 'main') { if (dir === 'left' && wide) enter('nav'); else if (dir === 'down') enter('music') || (!wide && enter('nav')); else if (dir === 'up') $('main').scrollTop = 0; }
  else if (part === 'nav') { if (dir === (wide ? 'right' : 'up')) enter('main'); else if (dir === 'down') enter('music'); }
  else if (dir === 'up') enter('main'); else if (dir === 'left' && wide) enter('nav'); else if (dir === 'down' && !wide) enter('nav');
}
var ARROW = {37:'left', 38:'up', 39:'right', 40:'down'};
addEventListener('keydown', function(e){
  var k = e.keyCode, a = document.activeElement, dir = ARROW[k], screen_ = !$('cinema').hidden, m = film || (at >= 0 ? audio : null);
  if (e.ctrlKey || e.metaKey || e.altKey) return;
  // Media keys on remotes: play/pause, play, pause, stop, rewind, forward
  if (k === 179 || k === 10252) { e.preventDefault(); if (m) toggle(m); return; }
  if (k === 415) { if (m && m.paused) toggle(m); return; }
  if (k === 19) { if (m) m.pause(); return; }
  if (k === 413) { if (screen_) leave(); else if (at >= 0) $('stop').click(); return; }
  if ((k === 412 || k === 417) && film) { jump(k === 412 ? -30 : 30); return; }
  // Back: Samsung 10009, LG 461, Escape on a keyboard
  if (k === 10009 || k === 461 || k === 27) {
    if (screen_ && !$('langs').hidden) { e.preventDefault(); closeLanguages(); $('lang').focus(); }
    else if (screen_) { e.preventDefault(); if (k === 27 && !tv && inFull()) return; leave(); }
    else if (k !== 27 && page !== 'home') { e.preventDefault(); history.back(); }
    return;
  }
  if (screen_) {
    var hiddenBar = $('cinema').classList.contains('idle'); if (dir || k === 13 || k === 32) { root.classList.add('keys'); wake(); }
    if (shown.kind === 'image') { if (dir === 'left' || dir === 'right') { e.preventDefault(); step(dir === 'left' ? -1 : 1); } else if (dir) { e.preventDefault(); move(dir); } return; }
    if ($('upnext').hidden && $('trouble').hidden && $('langs').hidden) {
      if (k === 32 && a.tagName !== 'BUTTON' || (k === 13 || k === 32) && (hiddenBar || a === $('fseek') || a === document.body)) { e.preventDefault(); toggle(film); return; }
      if (k === 70) { fullscreen(!inFull()); return; }
      if (k === 77) { $('mute').click(); return; }
      if ((dir === 'left' || dir === 'right') && (hiddenBar || a === $('fseek') || !tv && a !== $('vol') && !root.classList.contains('keys'))) {
        e.preventDefault(); $('fseek').focus(); jump(dir === 'left' ? -10 : 10); return; }
      if (dir && hiddenBar) { e.preventDefault(); $('fplay').focus(); return; }
    }
    if (dir && !(a === $('vol') && (dir === 'left' || dir === 'right'))) { e.preventDefault(); move(dir); }
    return;
  }
  if (!dir) { if (k === 9) root.classList.add('keys'); return; }
  if (a === $('mseek') && (dir === 'left' || dir === 'right')) { e.preventDefault(); audio.currentTime = Math.max(0, audio.currentTime + (dir === 'left' ? -10 : 10)); return; }
  if (a.tagName === 'INPUT' && a.type !== 'range' && (dir === 'left' || dir === 'right') && a.value) return;
  if (!tv && a === document.body) return;          // plain scrolling on a computer
  e.preventDefault(); root.classList.add('keys'); move(dir);
});
addEventListener('pointerdown', function(){ if (!tv) root.classList.remove('keys'); });
addEventListener('popstate', closeCinema);
addEventListener('hashchange', route);
addEventListener('pagehide', function(){ if (film) tell(true); });

/* ---------- uploads, one at a time ---------- */
var upText = '', busy = false;
function upload(files){
  files = Array.prototype.slice.call(files); if (!files.length || busy) return; busy = true;
  var to = folder, bad = [], i = 0;
  function next(){
    if (i === files.length) {
      var ok = files.length - bad.length; busy = false;
      upText = (ok ? 'Uploaded ' + count(ok, 'file') + '. ' : '') + (bad.length ? 'Not uploaded: ' + bad.join('; ') : '');
      libTime = 0; if (page === 'folders' && $('cinema').hidden) route(); setTimeout(function(){ if (!busy) upText = ''; }, 5000); return;
    }
    var f = files[i++], x = new XMLHttpRequest(), bar = el('progress', {max:1, value:0});
    upText = 'Uploading ' + f.name + ' (' + i + ' of ' + files.length + ')';
    function draw(){ var u = $('up'); if (u && !u.contains(bar)) { u.hidden = false; u.textContent = upText; u.append(bar); } } draw();
    x.open('PUT', '/upload/' + (to ? enc(to) + '/' : '') + encodeURIComponent(f.name));
    x.upload.onprogress = function(e){ draw(); if (e.lengthComputable) bar.value = e.loaded / e.total; };
    x.onload = function(){ if (x.status !== 200) { var m = ''; try { m = JSON.parse(x.responseText).error; } catch(e) {} bad.push(f.name + ': ' + (m || 'failed')); } next(); };
    x.onerror = function(){ bad.push(f.name + ': the upload was cut off'); next(); };
    x.send(f);
  }
  next();
}
$('files').onchange = function(){ upload(this.files); this.value = ''; };
function canDrop(){ return page === 'folders' && lib && lib.uploads && $('cinema').hidden; }
addEventListener('dragover', function(e){ e.preventDefault(); $('main').classList.toggle('drop', canDrop()); });
addEventListener('dragleave', function(e){ if (!e.relatedTarget) $('main').classList.remove('drop'); });
addEventListener('drop', function(e){ e.preventDefault(); $('main').classList.remove('drop'); if (canDrop()) upload(e.dataTransfer.files); });

route();
</script>
</body>
</html>
"""


# ---------------------------------------------------------------- starting up

def load_config():
    try:
        with open(CONFIG_FILE, encoding="utf-8") as f:
            data = json.load(f)
            return data if isinstance(data, dict) else {}
    except (OSError, ValueError):
        return {}


def save_config(config):
    try:
        fd = os.open(CONFIG_FILE, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
        with os.fdopen(fd, "w", encoding="utf-8") as f:
            json.dump(config, f, indent=2)
    except OSError as error:
        print("Could not remember these settings:", error)


def clean_folder(text):
    """Accept a typed path, or one made by dragging a folder into the terminal."""
    text = text.strip()
    if text.startswith("& "):             # Windows PowerShell adds this when you drag
        text = text[2:].strip()
    if len(text) > 1 and text[0] == text[-1] and text[0] in "'\"":
        text = text[1:-1]
    elif os.name != "nt":
        text = re.sub(r"\\(.)", r"\1", text)
    return os.path.realpath(os.path.expanduser(text))


def folder_problem(folder):
    """Why this folder cannot be shared, or None if it is fine."""
    if os.path.isfile(folder):
        return "That is a file, not a folder: " + folder
    if not os.path.isdir(folder):
        return "There is no folder at " + folder
    try:
        os.listdir(folder)
    except OSError:
        hint = ""
        if sys.platform == "darwin":
            hint = ("\nOn a Mac, allow Terminal in System Settings > Privacy & Security > "
                    "Files and Folders, then try again.")
        return "This computer does not let me open " + folder + hint
    return None


def ask_folder():
    print("\nWhich folder do you want to share?")
    print("Drag the folder into this window, or type its path, then press Enter.")
    while True:
        try:
            typed = input("Folder: ")
        except EOFError:
            sys.exit("\nNo folder given. You can also start with --folder and its path.")
        except KeyboardInterrupt:
            sys.exit("\nStopped.")
        if not typed.strip():
            continue
        folder = clean_folder(typed)
        problem = folder_problem(folder)
        if not problem:
            return folder
        print(problem)


def share(folder):
    """Point the web page at this folder. Also works while the server is running."""
    with Handler.library.lock:
        Handler.root = folder
        Handler.library.data = None


def set_pin(config, pin):
    """Use this PIN. Changing it signs every device out."""
    config["pin"] = pin
    Handler.pin = pin
    Handler.token = hmac.new(config["secret"].encode(), pin.encode(), hashlib.sha256).hexdigest()


def open_server(port, address="0.0.0.0", handler=Handler):
    """A server on this port, or on the next free one. None if there is none."""
    for number in range(port, port + 10):
        try:
            return Server((address, number), handler)
        except (OSError, OverflowError):
            continue
    return None


def keep_awake():
    """Stop a Mac from going to sleep while the server runs."""
    if sys.platform == "darwin":
        try:
            return subprocess.Popen(["caffeinate", "-i", "-w", str(os.getpid())])
        except OSError:
            pass
    return None


def lan_address():
    """This computer's address on the home network (nothing is actually sent)."""
    s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    try:
        s.connect(("192.0.2.1", 9))
        return s.getsockname()[0]
    except OSError:
        return "127.0.0.1"
    finally:
        s.close()


def qr_code(text):
    """A QR code for a short address, as {size, path} for an SVG. Byte mode, level L, mask 0."""
    data = text.encode()
    version, words, checks = (2, 34, 10) if len(data) <= 32 else (3, 55, 15)
    bits = "0100" + format(len(data), "08b") + "".join(format(b, "08b") for b in data) + "0000"
    bits += "0" * (-len(bits) % 8)
    code = [int(bits[i:i + 8], 2) for i in range(0, len(bits), 8)]
    code += [(0xEC, 0x11)[i % 2] for i in range(words - len(code))]

    def times(a, b):                      # multiplication in the field QR codes use
        out = 0
        while b:
            if b & 1:
                out ^= a
            a = a << 1 ^ (0x11D if a & 0x80 else 0)
            b >>= 1
        return out
    poly, power = [1], 1
    for _ in range(checks):
        poly = [x ^ times(y, power) for x, y in zip(poly + [0], [0] + poly)]
        power = times(power, 2)
    rest = code + [0] * checks
    for i in range(words):
        factor = rest[i]
        for j, p in enumerate(poly):
            rest[i + j] ^= times(p, factor)
    stream = "".join(format(b, "08b") for b in code + rest[words:])

    size = 17 + 4 * version
    grid = {}                             # (x, y): dark or not
    for cx, cy in ((3, 3), (size - 4, 3), (3, size - 4)):
        for x in range(cx - 4, cx + 5):
            for y in range(cy - 4, cy + 5):
                if 0 <= x < size and 0 <= y < size:
                    grid[x, y] = max(abs(x - cx), abs(y - cy)) not in (2, 4)
    for x in range(-2, 3):
        for y in range(-2, 3):
            grid[size - 7 + x, size - 7 + y] = max(abs(x), abs(y)) != 1
    for i in range(8, size - 8):
        grid[i, 6] = grid[6, i] = i % 2 == 0
    form = [0b111011111000100 >> i & 1 == 1 for i in range(15)]
    for i in range(15):
        grid[(8, i) if i < 6 else (8, i + 1) if i < 8 else (7, 8) if i == 8 else (14 - i, 8)] = form[i]
        grid[(size - 1 - i, 8) if i < 8 else (8, size - 15 + i)] = form[i]
    grid[8, size - 8] = True
    place, up = 0, True
    for right in [c for c in range(size - 1, 0, -2) if c > 6] + [5, 3, 1]:
        for y in range(size - 1, -1, -1) if up else range(size):
            for x in (right, right - 1):
                if (x, y) not in grid:
                    bit = place < len(stream) and stream[place] == "1"
                    grid[x, y] = bit != ((x + y) % 2 == 0)
                    place += 1
        up = not up
    path = "".join("M%d %dh1v1h-1z" % (x + 4, y + 4) for (x, y), dark in sorted(grid.items()) if dark)
    return {"size": size + 8, "path": path}


# ---------------------------------------------------------------- the control page

class App:
    """What the control page controls: the chosen folder and the server for your devices."""
    def __init__(self, config, uploads):
        self.config, self.folder, self.server, self.awake = config, "", None, None
        self.lock = threading.RLock()
        Handler.uploads = uploads

    def state(self):
        with self.lock:
            data = {"running": bool(self.server), "folder": self.folder, "pin": self.config["pin"],
                    "uploads": Handler.uploads}
            if self.server:
                port, now = self.server.server_address[1], time.time()
                data["address"] = "http://%s:%d" % (lan_address(), port)
                data["local"] = "http://127.0.0.1:%d" % port
                data["qr"] = qr_code(data["address"])
                data["ever"] = bool(Handler.seen)
                data["devices"] = sum(1 for when in list(Handler.seen.values()) if now - when < 300)
            return data

    def choose(self, text):
        folder = clean_folder(text)
        problem = folder_problem(folder) if text.strip() else "Choose a folder first"
        if problem:
            raise ValueError(problem)
        self.folder = folder
        share(folder)

    def start(self, folder, pin, uploads):
        with self.lock:
            if self.server:
                return
            pin = pin.strip()
            if len(pin) < 4:
                raise ValueError("The PIN needs at least 4 characters")
            self.choose(folder)
            server = open_server(self.config.get("port", 8000))
            if not server:
                raise ValueError("No free port found on this computer")
            set_pin(self.config, pin)
            save_config(self.config)
            Handler.uploads = uploads
            Handler.seen.clear()
            self.server, self.awake = server, keep_awake()
            threading.Thread(target=server.serve_forever, daemon=True).start()

    def stop(self):
        with self.lock:
            if self.server:
                self.server.stop()
                self.server = None
            if self.awake:
                self.awake.terminate()
                self.awake = None


def list_places():
    """Shortcuts for the folder picker: the usual folders and any disks."""
    home = os.path.expanduser("~")
    places = [("Home", home)]
    for name in ("Movies", "Videos", "Music", "Downloads", "Desktop"):
        places.append((name, os.path.join(home, name)))
    if os.name == "nt":
        places += [(c + ":", c + ":\\") for c in "ABCDEFGHIJKLMNOPQRSTUVWXYZ"]
    for base in ("/Volumes", os.path.join("/media", os.path.basename(home))):
        try:
            places += [(name, os.path.join(base, name)) for name in sorted(os.listdir(base))]
        except OSError:
            pass
    return [{"name": n, "path": p} for n, p in places if os.path.isdir(p)]


def browse(text):
    """The folders inside a folder, for the picker."""
    folder = clean_folder(text) if text.strip() else os.path.expanduser("~")
    problem = folder_problem(folder)
    if problem:
        raise ValueError(problem)
    folders, count = [], {"video": 0, "audio": 0}
    for name in os.listdir(folder):
        full = os.path.join(folder, name)
        if name.startswith((".", "$")):
            continue
        if os.path.isdir(full):
            folders.append({"name": name, "path": full, "kind": "folder"})
        elif kind_of(name) in count:
            count[kind_of(name)] += 1
    holds = ["%d %s%s" % (n, word, "" if n == 1 else "s")
             for n, word in ((count["video"], "video"), (count["audio"], "song")) if n]
    parent = os.path.dirname(folder)
    return {"path": folder, "parent": parent if parent != folder else "", "places": list_places(),
            "folders": sorted(folders, key=natural), "holds": ", ".join(holds)}


class Control(Handler):
    """The control page. It listens on this computer only, never on the Wi-Fi."""
    app = None
    key = ""

    def allowed(self):
        # The key stops other programs and web sites on this computer from using the page.
        port = self.server.server_address[1]
        if self.headers.get("Host") not in ("127.0.0.1:%d" % port, "localhost:%d" % port):
            return False
        try:
            given = SimpleCookie(self.headers.get("Cookie", ""))["control_%d" % port].value
        except Exception:
            return False
        return hmac.compare_digest(given.encode(), self.key.encode())

    def do_GET(self):
        url = urlsplit(self.path)
        query = parse_qs(url.query)
        if url.path == "/" and "key" in query:
            if not hmac.compare_digest(query["key"][0].encode(), self.key.encode()):
                return self.reply(403, "This link is old. Use the one in the server's terminal window.")
            return self.reply(303, headers=[("Location", "/"), (
                "Set-Cookie", "control_%d=%s; Path=/; HttpOnly; SameSite=Strict"
                % (self.server.server_address[1], self.key))])
        if not self.allowed():
            return self.reply(403, "Open the control page with the link in the server's terminal window.")
        if url.path == "/":
            return self.reply(200, CONTROL_PAGE, "text/html; charset=utf-8", [("X-Frame-Options", "DENY")])
        if url.path == "/api/state":
            return self.json(self.app.state())
        if url.path == "/api/folders":
            try:
                return self.json(browse(query.get("path", [""])[0]))
            except (ValueError, OSError) as error:
                return self.json({"error": str(error)}, 400)
        self.json({"error": "Not found"}, 404)

    def do_POST(self):
        if not self.allowed():
            return self.refuse(403, "Not allowed")
        path, app = urlsplit(self.path).path, self.app
        try:
            data = self.body(20000)
            if path == "/api/start":
                app.start(str(data["folder"]), str(data["pin"]), data["uploads"] is True)
            elif path == "/api/stop":
                app.stop()
            elif path == "/api/folder":
                app.choose(str(data["folder"]))
            elif path == "/api/uploads":
                Handler.uploads = data["on"] is True
            elif path == "/api/quit":
                app.stop()
                threading.Timer(0.3, self.server.shutdown).start()
            else:
                return self.refuse(404, "Not found")
        except KeyError:
            return self.refuse(400, "Bad request")
        except ValueError as error:
            return self.refuse(400, str(error) or "Bad request")
        self.json(app.state())

    def do_PUT(self):
        self.refuse(404, "Not found")


def has_screen():
    """Is there a browser to open here? Not over SSH, nor on a Linux computer without a desktop."""
    if os.environ.get("SSH_CONNECTION"):
        return False
    return not sys.platform.startswith("linux") or bool(
        os.environ.get("DISPLAY") or os.environ.get("WAYLAND_DISPLAY"))


def run_control(config, uploads):
    """Open the control page in the browser and wait until it says quit."""
    control = open_server(8900, "127.0.0.1", Control)
    if not control:
        sys.exit("Could not open the control page. Try again with --terminal")
    Control.app = app = App(config, uploads)
    Control.key = secrets.token_urlsafe(24)
    link = "http://127.0.0.1:%d/?key=%s" % (control.server_address[1], Control.key)
    print("\n  The control page is opening in your browser.")
    print("  If it does not, or you closed it, open this link on this computer:")
    print("\n      %s" % link)
    print("\n  Keep this window open. Press Ctrl+C to stop.\n", flush=True)
    threading.Thread(target=webbrowser.open, args=(link,), daemon=True).start()
    try:
        control.serve_forever()
    except KeyboardInterrupt:
        pass
    app.stop()
    control.server_close()
    print("\nStopped.")


CONTROL_PAGE = r"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<link rel="icon" href="data:,">
<title>Media server control</title>
<style>
:root{--bg:#14201d;--panel:#1d2c28;--raise:#29403a;--line:#304640;--text:#eef3ee;--soft:#a3b5ae;--hot:#f4b942;--ink:#1b1504;--bad:#ff9d8a;--good:#7fd6a4}
*{box-sizing:border-box}
[hidden]{display:none!important}
body{margin:0;background:var(--bg);color:var(--text);font:16px/1.45 system-ui,-apple-system,"Segoe UI",Roboto,sans-serif}
main{max-width:720px;margin:0 auto;padding:36px 20px 60px}
button,input{font:inherit;color:inherit}
button{cursor:pointer}
:focus-visible{outline:3px solid var(--hot);outline-offset:2px}
header{display:flex;align-items:center;justify-content:space-between;gap:16px;margin-bottom:26px}
h1{margin:0;font-size:28px;line-height:1.2}
#light{display:flex;align-items:center;gap:8px;color:var(--soft);white-space:nowrap}
#light::before{content:"";width:12px;height:12px;border-radius:50%;background:#5e7d73}
#light.on{color:var(--good)}#light.on::before{background:var(--good)}
.btn{background:var(--raise);border:0;border-radius:10px;min-height:46px;padding:0 18px;font-weight:600;white-space:nowrap}
.btn:hover{filter:brightness(1.12)}
.btn.main{background:var(--hot);color:var(--ink)}
.btn.wide{width:100%;min-height:56px;font-size:18px;margin-top:26px}
.btn:disabled{opacity:.45;cursor:default;filter:none}
.row{display:flex;align-items:center;gap:16px;padding:18px 0;border-top:1px solid var(--line)}
.row>div{flex:1;min-width:0}
.row b{display:block}
.row span{color:var(--soft);overflow-wrap:anywhere}
.field{background:var(--panel);border:1px solid var(--line);border-radius:10px;min-height:46px;padding:0 14px;min-width:0}
#pin{width:150px;text-align:center;font-size:19px;letter-spacing:.12em}
#pin:disabled{opacity:.75}
.switch{appearance:none;-webkit-appearance:none;width:54px;height:32px;border-radius:16px;background:var(--raise);position:relative;cursor:pointer;margin:0;flex:none}
.switch::after{content:"";position:absolute;left:4px;top:4px;width:24px;height:24px;border-radius:50%;background:var(--soft);transition:transform .15s}
.switch:checked{background:var(--hot)}.switch:checked::after{transform:translateX(22px);background:var(--ink)}
#live{display:flex;align-items:center;gap:26px;background:var(--panel);border-radius:14px;padding:22px;margin-bottom:22px}
#live>div{min-width:0;flex:1}
#live p{margin:0;color:var(--soft)}
#address{font-size:26px;font-weight:700;overflow-wrap:anywhere;margin:4px 0 2px;user-select:all}
#live .btns{display:flex;flex-wrap:wrap;gap:10px;margin-top:16px}
#live figure{margin:0;flex:none;text-align:center;color:var(--soft);font-size:14px}
#qr{display:block;width:164px;height:164px;background:#fff;border-radius:8px;margin-bottom:6px}
@media(max-width:560px){#live{flex-direction:column-reverse;align-items:stretch}#qr{margin:0 auto 6px}}
#msg{min-height:1.5em;margin:14px 0 0;color:var(--soft)}
#msg.bad{color:var(--bad)}
#quit{background:none;border:0;color:var(--soft);text-decoration:underline;padding:10px 0;margin-top:18px}
dialog{width:min(640px,calc(100vw - 32px));height:min(640px,calc(100vh - 32px));background:var(--bg);color:var(--text);border:1px solid var(--line);border-radius:14px;padding:0}
dialog[open]{display:flex;flex-direction:column}
dialog::backdrop{background:rgba(0,0,0,.65)}
dialog h2{margin:0;font-size:20px;padding:18px 20px 12px}
#places{display:flex;flex-wrap:wrap;gap:8px;padding:0 20px 12px}
#places button{background:var(--panel);border:1px solid var(--line);border-radius:20px;min-height:36px;padding:0 14px}
#path{display:flex;gap:8px;padding:0 20px 12px}
#path input{flex:1}
#folders{flex:1;overflow:auto;list-style:none;margin:0;padding:0 12px;border-top:1px solid var(--line)}
#folders button{width:100%;background:none;border:0;text-align:left;padding:11px 10px;border-radius:8px;display:flex;align-items:center;gap:12px;overflow-wrap:anywhere}
#folders button:hover{background:var(--raise)}
#folders svg{width:22px;height:22px;fill:var(--hot);flex:none}
#folders p{color:var(--soft);padding:0 10px}
dialog footer{display:flex;align-items:center;gap:10px;padding:14px 20px;border-top:1px solid var(--line)}
#here{flex:1;min-width:0;color:var(--soft)}
#here.bad{color:var(--bad)}
</style>
</head>
<body>
<main id="panel">
  <header><h1>Media server</h1><div id="light" role="status">Off</div></header>
  <section id="live" aria-label="Address" hidden>
    <div>
      <p>Open this on your TV, phone or computer, on the same Wi-Fi:</p>
      <div id="address"></div>
      <p id="devices"></p>
      <div class="btns"><button class="btn" id="copy">Copy address</button><button class="btn" id="open">Open media page</button></div>
    </div>
    <figure><svg id="qr" role="img" aria-label="QR code of the address"><path fill="#000"/></svg>Scan with a phone</figure>
  </section>
  <div class="row"><div><b>Folder to share</b><span id="folder">Not chosen yet</span></div><button class="btn" id="choose">Choose folder</button></div>
  <div class="row"><div><label for="pin"><b>PIN</b></label><span id="pinhint"></span></div><input class="field" id="pin" autocomplete="off" maxlength="40"></div>
  <div class="row"><div><label for="uploads"><b>Allow uploads</b></label><span>Devices can add files to this folder</span></div><input type="checkbox" class="switch" id="uploads"></div>
  <button class="btn main wide" id="go" disabled>Start sharing</button>
  <p id="msg" role="status"></p>
  <button id="quit">Quit the server program</button>
</main>
<main id="off" hidden><h1>The server is off</h1><p id="offtext"></p></main>

<dialog id="picker" aria-labelledby="ptitle">
  <h2 id="ptitle">Choose a folder to share</h2>
  <div id="places"></div>
  <form id="path"><input class="field" id="where" aria-label="Folder path" autocomplete="off" spellcheck="false"><button class="btn">Go</button></form>
  <ul id="folders"></ul>
  <footer><div id="here" role="status"></div><button class="btn" id="cancel">Cancel</button><button class="btn main" id="use">Use this folder</button></footer>
</dialog>

<script>
const $ = id => document.getElementById(id);
const FOLDER = 'M3 5h7l2 2h9v12H3z', UP = 'M11 20V8.8l-4.3 4.3-1.4-1.4L12 5l6.7 6.7-1.4 1.4L13 8.8V20z';
let state = {}, folder = '', at = '', gone = false, misses = 0;

async function api(url, data){
  const r = await fetch(url, data ? {method:'POST', body:JSON.stringify(data)} : {});
  const d = await r.json().catch(() => ({}));
  if (!r.ok) throw new Error(d.error || 'Something went wrong');
  return d;
}
function say(text, bad){ $('msg').textContent = text; $('msg').className = bad ? 'bad' : ''; }
function off(text){ gone = true; $('picker').close(); $('panel').hidden = true; $('off').hidden = false; $('offtext').textContent = text; }

function show(s){
  const first = !('running' in state), changed = state.running !== s.running; state = s;
  if (first || changed) { $('pin').value = s.pin; $('uploads').checked = s.uploads; }
  if (s.folder) folder = s.folder;
  $('folder').textContent = folder || 'Not chosen yet';
  $('light').textContent = s.running ? 'Sharing' : 'Off'; $('light').className = s.running ? 'on' : '';
  $('go').textContent = s.running ? 'Stop sharing' : 'Start sharing';
  $('go').className = 'btn wide' + (s.running ? '' : ' main'); $('go').disabled = !folder;
  $('choose').className = 'btn' + (folder ? '' : ' main');
  $('pin').disabled = s.running;
  $('pinhint').textContent = s.running ? 'Enter this on each device. Stop sharing to change it' : 'Each device enters this once. 4 characters or more';
  $('live').hidden = !s.running;
  if (s.running) {
    $('address').textContent = s.address;
    $('devices').textContent = !s.ever ? 'No device has connected yet' : s.devices + (s.devices === 1 ? ' device' : ' devices') + ' active in the last 5 minutes';
    $('qr').setAttribute('viewBox', '0 0 ' + s.qr.size + ' ' + s.qr.size); $('qr').firstChild.setAttribute('d', s.qr.path);
  }
}
async function refresh(){
  if (gone) return;
  try { show(await api('/api/state')); misses = 0; }
  catch(e) { if (++misses > 2 && !gone) off('The program has stopped. Run media_server.py again to open a new control page.'); }
}

$('go').onclick = async () => {
  $('go').disabled = true;
  try {
    if (state.running) { show(await api('/api/stop', {})); say('Stopped. Your devices cannot open the folder now.'); }
    else { show(await api('/api/start', {folder, pin:$('pin').value, uploads:$('uploads').checked})); say('Sharing is on. You can close this page, but keep the program running.'); }
  } catch(e) { say(e.message, true); }
  $('go').disabled = !folder;
};
$('uploads').onchange = async () => {
  if (!state.running) return;
  try { show(await api('/api/uploads', {on:$('uploads').checked})); say($('uploads').checked ? 'Uploads are on.' : 'Uploads are off.'); }
  catch(e) { $('uploads').checked = state.uploads; say(e.message, true); }
};
$('copy').onclick = () => navigator.clipboard.writeText(state.address).then(() => say('Address copied.'), () => say('Could not copy. Select the address and copy it.', true));
$('open').onclick = () => window.open(state.local, '_blank', 'noopener');
$('quit').onclick = async () => {
  if (state.running && !confirm('Quit the server? Films playing on your devices will stop.')) return;
  try { await api('/api/quit', {}); } catch(e) {}
  off('Run media_server.py again when you want to share.');
};

/* folder picker: the server lists the folders, because a browser never sees real paths */
function line(text, d, path){
  const b = document.createElement('button'), li = document.createElement('li');
  b.innerHTML = '<svg viewBox="0 0 24 24" aria-hidden="true"><path d="' + d + '"/></svg>';
  b.append(text); b.onclick = () => browse(path); li.append(b); return li;
}
async function browse(path){
  let d;
  try { d = await api('/api/folders?path=' + encodeURIComponent(path)); }
  catch(e) { $('here').textContent = e.message; $('here').className = 'bad'; return; }
  at = d.path; $('where').value = d.path; $('here').textContent = d.holds; $('here').className = '';
  $('places').replaceChildren(...d.places.map(p => { const b = document.createElement('button'); b.textContent = p.name; b.onclick = () => browse(p.path); return b; }));
  const list = d.folders.map(f => line(f.name, FOLDER, f.path));
  if (d.parent) list.unshift(line('Up one folder', UP, d.parent));
  if (!d.folders.length) { const li = document.createElement('li'); li.innerHTML = '<p>No folders inside this one.</p>'; list.push(li); }
  $('folders').replaceChildren(...list); $('folders').scrollTop = 0;
}
$('choose').onclick = () => { $('picker').showModal(); browse(folder); };
$('cancel').onclick = () => $('picker').close();
$('path').onsubmit = e => { e.preventDefault(); browse($('where').value); };
$('use').onclick = async () => {
  try {
    if (state.running) { show(await api('/api/folder', {folder:at})); say('Now sharing the new folder. Refresh the page on your devices.'); }
    else { folder = at; show(state); say(''); }
    $('picker').close(); if (!state.running) $('go').focus();
  } catch(e) { $('here').textContent = e.message; $('here').className = 'bad'; }
};
refresh(); setInterval(refresh, 3000);
</script>
</body>
</html>
"""


def main():
    parser = argparse.ArgumentParser(description="Share a folder and play its movies and music in a browser.")
    parser.add_argument("--terminal", "--no-window", action="store_true",
                        help="ask for the folder in the terminal, without the control page")
    parser.add_argument("--folder", help="folder to share this time, without asking (uses the terminal)")
    parser.add_argument("--pin", help="PIN people must enter, 4 characters or more (remembered)")
    parser.add_argument("--port", type=int, help="port number (default 8000, remembered)")
    parser.add_argument("--no-upload", action="store_true", help="do not allow uploads")
    args = parser.parse_args()

    config = load_config()
    config.pop("folder", None)            # older versions remembered the folder
    config.setdefault("secret", secrets.token_hex(32))
    config.setdefault("pin", "%06d" % secrets.randbelow(1000000))
    if args.pin is not None:
        if len(args.pin.strip()) < 4:
            parser.error("the PIN needs at least 4 characters")
        config["pin"] = args.pin.strip()
    if args.port:
        if not 1 <= args.port <= 65535:
            parser.error("the port must be between 1 and 65535")
        config["port"] = args.port

    if not args.folder and not args.terminal and has_screen():
        return run_control(config, not args.no_upload)

    if args.folder:
        folder = clean_folder(args.folder)
        if folder_problem(folder):
            parser.error(folder_problem(folder))
    else:
        folder = ask_folder()
    set_pin(config, config["pin"])
    save_config(config)
    share(folder)
    Handler.uploads = not args.no_upload
    server = open_server(config.get("port", 8000))
    if not server:
        sys.exit("No free port found. Try another one with --port")
    keep_awake()

    port = server.server_address[1]
    print("\n  Sharing  %s" % folder)
    print("\n  On your TV, phone or another computer, on the same Wi-Fi, open:")
    print("\n      http://%s:%d" % (lan_address(), port))
    if sys.platform == "darwin" and socket.gethostname().endswith(".local"):
        print("      http://%s:%d  (also works on most devices)" % (socket.gethostname(), port))
    print("\n      PIN: %s" % Handler.pin)
    if not FFMPEG:
        print("\n  Tip: install ffmpeg to get pictures for your films and songs.")
    print("\n  Keep this window open. Press Ctrl+C to stop.\n", flush=True)
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        print("\nStopped.")
    finally:
        server.server_close()


if __name__ == "__main__":
    main()
