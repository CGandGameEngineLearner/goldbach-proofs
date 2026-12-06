"""Build and verify the manifest for the website's public release files."""
import hashlib
import json
import re
from html import escape
from pathlib import Path

if __package__:
    from . import qr
else:
    import qr

# Only these checked-in browser resources are published. Do not walk the release directory.
PUBLIC_FILES = {
    "agent-icons.svg": "image/svg+xml",
    "discussion.js": "text/javascript",
    "goldbach-icon.svg": "image/svg+xml",
    "presence.js": "text/javascript",
    "share-card.css": "text/css",
    "share-card.js": "text/javascript",
    "site.css": "text/css",
    "site.js": "text/javascript",
    "sponsor-settings.css": "text/css",
    "sponsor-upload.js": "text/javascript",
    "stage-results.png": "image/png",
    "theme.js": "text/javascript",
    "wechat.svg": "image/svg+xml",
}
MANIFEST_DIR = ".static-cdn"
CACHE_CONTROL = "public, max-age=31536000, immutable"
ASSET_ATTRIBUTE = re.compile(
    r'(<(?:script|link|img|a)\b[^<>]*?\s)(src|href)="([^"<>]+)"'
)


def read_files(root):
    data = {}
    for name in PUBLIC_FILES:
        path = Path(root) / name
        if path.is_symlink() or not path.is_file():
            raise ValueError(f"Expected a regular static asset: {name}")
        data[name] = path.read_bytes()
    # Releases predating the invite file retain their original bundle and manifest.
    invites = Path(root) / qr.INVITES_FILE
    if invites.exists() or invites.is_symlink():
        for path, (url, style) in qr.load_invites(root).items():
            data[path[1:]] = qr.svg(url, style=style).encode("utf-8")
    return data


def content_type(name):
    return "image/svg+xml" if "/" + name in qr.INVITE_STYLES else PUBLIC_FILES[name]


def bundle_id(files):
    hashes = {name: hashlib.sha256(data).hexdigest() for name, data in files.items()}
    index = json.dumps(hashes, sort_keys=True, separators=(",", ":")).encode("ascii")
    return hashlib.sha256(index).hexdigest()


def object_key(bundle, name):
    return f"assets/site/{bundle}/{name}"


def manifest(bundle, storage, names):
    return {
        "version": 1,
        "bundle": bundle,
        "target": list(storage.storage_target()),
        "urls": {name: storage.cdn_url(object_key(bundle, name)) for name in names},
    }


def matching_manifest(marker, expected):
    try:
        return json.loads(marker.read_bytes()) == expected
    except (ValueError, OSError):
        return False


def published_urls(root, storage):
    """Activate only a completed publication for this exact content and CDN destination."""
    try:
        files = read_files(root)
        bundle = bundle_id(files)
        marker = Path(root) / MANIFEST_DIR / (bundle + ".json")
        if not marker.is_file():
            return {}
        expected = manifest(bundle, storage, files)
        if matching_manifest(marker, expected):
            return expected["urls"]
    except (ValueError, OSError, RuntimeError):
        pass
    return {}


def rewrite_page(page, urls, prefix=""):
    """Rewrite browser src/href attributes. Data attributes and API links stay same-origin."""
    if not urls:
        return page

    def replace(match):
        head, attr, original = match.groups()
        path, _, query = original.partition("?")
        if query and not re.fullmatch(r"v=[a-f0-9]{8}", query):
            return match.group(0)
        for base in (prefix, "/goldbach/", "/"):
            if path.startswith(base) and (name := path[len(base):]) in urls:
                site_script = ""
                if name in ("site.js", "share-card.js") and head.startswith("<script"):
                    # These two scripts build same-origin API and login URLs from their own path.
                    site_script = f' data-site-script="{original}"'
                return f'{head}{attr}="{escape(urls[name], quote=True)}"{site_script}'
        return match.group(0)

    return ASSET_ATTRIBUTE.sub(replace, page)
