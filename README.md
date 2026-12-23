# Home Media Server

I wanted to play the movies and music on one computer from my TV, my phone and my other computers, without installing a big media centre or copying files around. So this is one Python file. Run it, pick a folder, and open the address it gives you on any device on the same Wi-Fi.

There's nothing to `pip install`. If you have Python 3.7 or newer, you're ready.

## Getting started

```
python3 media_server.py
```

On Windows, use `python media_server.py`.

A control page opens in your browser. From there:

1. Click **Choose folder** and pick the folder with your movies and music.
2. Click **Start sharing**.
3. Scan the QR code with your phone, or type the address into your TV's browser.
4. Enter the PIN shown on the control page. Each device only has to do this once, unless you change the PIN.

Keep the terminal window open while you're watching. You can close the control page; sharing carries on. To get it back, use the link printed in the terminal.

It asks for the folder every time it starts. That's on purpose, so you always know what you're sharing.

## What it does

- Plays movies and music in the browser, and lets you skip to any point
- Remembers where you stopped, so you can start a film on your phone and finish it on the TV
- Starts the next episode by itself
- Shows subtitles if `Film.srt` or `Film.vtt` is next to `Film.mp4`
- Shows your photos too
- Searches, downloads and uploads (you can turn uploads off)

The layout changes to suit the screen. On a TV you can do everything with the remote's arrows, OK and Back. If your TV doesn't get the large layout by itself, choose **TV view** at the bottom of the side menu.

On a computer, Space pauses, the left and right arrows skip 10 seconds, F is full screen and M mutes.

## If a video won't play

It's almost always the format. The server sends files as they are and doesn't convert them, so it depends on what the browser can handle. MP4 (H.264 video with AAC audio) is the safe choice. MKV and AVI are hit and miss, and sometimes play without sound.

For those, press the **VLC** button in the player. It needs the free VLC app on that device. Samsung and LG TVs don't get the button, so there you'll need an MP4 copy.

## Pictures for movies and albums

Install [ffmpeg](https://ffmpeg.org) and the pictures are made for you. On a Mac with Homebrew, that's `brew install ffmpeg`.

If you'd rather use your own, put `Film.jpg` next to `Film.mp4`, or `cover.jpg` in a music folder.

## Options

| Option | What it does |
|---|---|
| `--terminal` | Asks for the folder in the terminal, with no control page |
| `--folder ~/Movies` | Shares this folder straight away, without asking |
| `--pin 482913` | Sets the PIN (4 characters or more). It's remembered |
| `--port 8080` | Uses another port instead of 8000. It's remembered |
| `--no-upload` | Starts with uploads turned off |

If you connect over SSH, it uses the terminal automatically.

## Other devices can't connect?

- Check that they're on the same Wi-Fi. Guest networks often block devices from seeing each other.
- Allow Python through the firewall on the server computer.
- Check the address again. Your router can give the computer a new one after a restart.
- If port 8000 is busy, the server moves to the next free one, so the number at the end may have changed.

On a Mac, if it says it can't open a folder, allow Terminal under **System Settings > Privacy & Security > Files and Folders**.

## Please keep it at home

This is made for your own Wi-Fi. The connection is plain HTTP, not encrypted, so **don't forward its port on your router**.

Within your network, every device needs the PIN, and five wrong tries lock that device out for a minute. Devices can only see the folder you chose, hidden files stay hidden, and nothing can be deleted or overwritten from the web page. The control page only opens on the server computer itself.

## Files it creates

It keeps a few things in your home folder:

- `.media_server.json`: your PIN and settings
- `.media_server_progress.json`: where you stopped in each film
- `.media_server_thumbs`: the pictures made by ffmpeg

You can delete any of them while the server is stopped. If you delete the first one, you'll get a new PIN and have to sign in again on every device.

## Known limits

- One folder at a time. To share two, put them inside one parent folder.
- No video conversion.
- No separate users. Everyone with the PIN sees the same files and the same "Continue watching" list.
- So far it has been tested mainly on Linux with Chrome. TV browsers vary a lot, so yours may have its own quirks.
