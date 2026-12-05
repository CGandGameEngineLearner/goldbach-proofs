"""Render the anonymous Chinese homepage for an already published local release."""
import base64
import json
import os
import re
import secrets
import shutil
import sys
import tempfile
from html import escape, unescape
from pathlib import Path
from urllib.parse import urljoin, urlsplit

from start_local import URL, sync_app


APP_LINK = re.compile(r'(<(?:a|script|details)\b[^<>]*?\s(?:href|data-site-script|data-endpoint)=")([^"<>]+)"')


def link_to_app(match, base):
    url = unescape(match[2])
    if url.startswith(("#", "//")) or urlsplit(url).scheme:
        return match[0]
    return f'{match[1]}{escape(urljoin(base, url), quote=True)}"'


def render(root, release):
    base = (release.get("app_url") or URL).rstrip("/") + "/"
    app_url = urlsplit(base)
    if (app_url.scheme not in ("http", "https") or not app_url.hostname or app_url.username is not None
            or app_url.password is not None or app_url.query or app_url.fragment):
        raise ValueError("GOLDBACH_PREVIEW_BASE_URL must be an HTTP(S) site URL without credentials, query or fragment")
    with tempfile.TemporaryDirectory(prefix="goldbach-html-") as work:
        work = Path(work)
        sync_app(work)
        app = work / "app"
        sys.path.insert(0, str(app))
        import site_assets

        files = site_assets.read_files(root)
        if site_assets.bundle_id(files) != release["bundle"]:
            raise ValueError("Static files changed after publication. Run the local publisher again.")
        for name, data in files.items():
            (app / name).write_bytes(data)
        invites = root / site_assets.qr.INVITES_FILE
        if invites.is_file():
            shutil.copyfile(invites, app / invites.name)
        template = root / "zh.html"
        if template.is_symlink():
            raise ValueError("Expected a regular homepage template")
        if template.is_file():
            shutil.copyfile(template, app / "zh.html")

        # The website's normal renderer uses a catalogue and SQLite, even for a signed-out page.
        # All state for this one-off render belongs to this temporary directory.
        (work / "webhook").write_bytes(secrets.token_bytes(32))
        os.environ.update(CREDENTIALS_DIRECTORY=str(work), STATE_DIRECTORY=str(work))
        if release.get("published_images"):
            os.environ["GOLDBACH_IMAGE_CDN"] = "1"
        import server

        server.PUBLISHED_ASSETS = release["urls"]
        page = server.render_homepage("goldbach", "zh", {})
        for path in server.QR_CODES:
            name = path.lstrip("/")
            src = f'src="{name}?v={server.ASSET_VERSIONS[name]}"'
            if src in page:
                image = base64.b64encode(server.qr_asset(path)).decode("ascii")
                page = page.replace(src, f'src="data:image/svg+xml;base64,{image}"')
        if "data-brand-sprite=" in page:
            # file:// pages cannot fetch the same-origin SVG sprite used by the rankings.
            sprite = files["agent-icons.svg"].decode("utf-8").replace("<svg ", '<svg id="agent-brand-sprite" ', 1)
            page = page.replace("</body>", sprite + "\n</body>", 1)
        return APP_LINK.sub(lambda match: link_to_app(match, base), page)


if __name__ == "__main__":
    html = render(Path(sys.argv[1]), json.load(sys.stdin))
    sys.stdout.buffer.write(html.encode("utf-8"))
