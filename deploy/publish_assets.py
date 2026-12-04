"""Publish an immutable bundle of public static assets before the website restarts."""
import argparse
import json
import os
import tempfile
from pathlib import Path

if __package__:
    from . import site_assets
else:
    import site_assets


def publish_assets(root, *, manifest_dir=None, dry_run=False):
    """Upload the exact bytes captured for this release. Commit the local marker last."""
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
    record = site_assets.manifest(bundle, public_storage)
    if site_assets.matching_manifest(marker, record):
        return result
    for name, data in files.items():
        public_storage.put_object(keys[name], data, site_assets.PUBLIC_FILES[name], site_assets.CACHE_CONTROL)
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
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parent,
                        help="Directory containing the reviewed release assets")
    parser.add_argument("--manifest-dir", type=Path,
                        help="Local manifest directory (default: ROOT/.static-cdn)")
    parser.add_argument("--dry-run", action="store_true", help="Print object keys without uploading or writing a manifest")
    args = parser.parse_args()
    print(json.dumps(publish_assets(args.root, manifest_dir=args.manifest_dir, dry_run=args.dry_run), indent=2))
