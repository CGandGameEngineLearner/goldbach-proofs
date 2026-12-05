"""Publish an immutable bundle of public static assets before the website restarts."""
import argparse
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path
from urllib.error import HTTPError

if __package__:
    from . import site_assets
else:
    import site_assets


def write_previews(root, record, preview_dir):
    if __package__:
        from .publish_site import atomic
    else:
        from publish_site import atomic

    renderer = Path(__file__).resolve().parents[1] / "tools" / "render_site_preview.py"
    # The renderer gets public URLs and its own temporary site state, never publisher credentials.
    env = {key: os.environ[key] for key in ("PATH", "SystemRoot", "WINDIR", "TMPDIR", "TEMP", "TMP", "LANG", "LC_ALL")
           if key in os.environ}
    public = {"bundle": record["bundle"], "urls": record["urls"],
              "app_url": os.environ.get("GOLDBACH_PREVIEW_BASE_URL"),
              "published_images": os.environ.get("GOLDBACH_IMAGE_CDN") == "1"
                                  and record["target"] == ["goldbach-web", "cn-beijing", "https://static.goldbach.tech"]}
    page = subprocess.check_output(
        [sys.executable, "-B", str(renderer), str(root.resolve())],
        input=json.dumps(public).encode("utf-8"), env=env,
    )
    directory = Path(preview_dir).resolve()
    versioned = directory / f"index-{record['bundle']}.html"
    latest = directory / "index.html"
    directory.mkdir(parents=True, exist_ok=True)
    # Two exports can share an asset hash while their HTML templates differ.
    with (directory / ".html-publish.lock").open("a+b") as lock:
        if os.name == "nt":
            import msvcrt
            lock.seek(0)
            msvcrt.locking(lock.fileno(), msvcrt.LK_LOCK, 1)
        else:
            import fcntl
            fcntl.flock(lock, fcntl.LOCK_EX)
        atomic(versioned, page)
        atomic(latest, page)
    return {"latest": str(latest), "versioned": str(versioned)}


def publish_assets(root, *, manifest_dir=None, dry_run=False, preview_dir=None):
    """Upload the release, then export the requested local previews."""
    root = Path(root)
    files = site_assets.read_files(root)
    bundle = site_assets.bundle_id(files)
    keys = {name: site_assets.object_key(bundle, name) for name in files}
    result = {"bundle": bundle, "objects": keys, "dry_run": dry_run}
    if dry_run:
        return result
    if __package__:
        from . import public_storage
    else:
        import public_storage
    directory = Path(manifest_dir) if manifest_dir is not None else root / site_assets.MANIFEST_DIR
    marker = directory / (bundle + ".json")
    record = site_assets.manifest(bundle, public_storage, files)
    existing = site_assets.matching_manifest(marker, record)
    if not existing:
        for name, data in files.items():
            public_storage.put_object(keys[name], data, site_assets.content_type(name), site_assets.CACHE_CONTROL)
    for name, data in files.items():
        key, mime = keys[name], site_assets.content_type(name)
        try:
            public_storage.verify_object(key, data, mime)
        except HTTPError as error:
            if not existing or error.code not in (403, 404, 410):
                raise
            public_storage.put_object(key, data, mime, site_assets.CACHE_CONTROL)
            public_storage.verify_object(key, data, mime)
    if not existing:
        directory.mkdir(mode=0o755, parents=True, exist_ok=True)
        fd, tmp = tempfile.mkstemp(dir=directory)
        try:
            with os.fdopen(fd, "w", encoding="utf-8") as handle:
                json.dump(record, handle, sort_keys=True)
                handle.flush()
                os.fsync(handle.fileno())
            os.chmod(tmp, 0o644)
            os.replace(tmp, marker)
        finally:
            Path(tmp).unlink(missing_ok=True)
    if preview_dir is not None:
        result["html"] = write_previews(root, record, preview_dir)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parent,
                        help="Directory containing the reviewed release assets")
    parser.add_argument("--manifest-dir", type=Path,
                        help="Local manifest directory (default: ROOT/.static-cdn)")
    parser.add_argument("--preview-dir", type=Path,
                        help="After publication, write index.html and index-<bundle>.html here")
    parser.add_argument("--dry-run", action="store_true", help="Print object keys without uploading or writing a manifest")
    args = parser.parse_args()
    print(json.dumps(publish_assets(args.root, manifest_dir=args.manifest_dir, dry_run=args.dry_run,
                                    preview_dir=args.preview_dir), indent=2, ensure_ascii=False))
