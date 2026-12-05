"""Publish the public image bundle, then record exactly what the CDN serves."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import sys
import tempfile
from urllib.request import Request, urlopen

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "deploy"))
import image_cdn
import public_storage
import site_assets


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upload", action="store_true", help="Upload to goldbach-web, verify and update the release receipt")
    args = parser.parse_args()
    files = list(image_cdn.asset_files())
    if not image_cdn.PUBLIC_FILES.keys() <= {name for name, _, _ in files}:
        raise SystemExit("The release is missing a public asset.")
    hashes = {name: hashlib.sha256(body).hexdigest() for name, _, body in files}
    bundle = site_assets.bundle_id({name: body for name, _, body in files})

    if args.upload:
        if public_storage.storage_target() != ("goldbach-web", "cn-beijing", image_cdn.ORIGIN):
            raise SystemExit("Select the goldbach-web production image target before publishing.")
        for name, mime, body in files:
            public_storage.put_object(site_assets.object_key(bundle, name), body, mime, site_assets.CACHE_CONTROL)
    if args.upload:
        urls = {name: public_storage.cdn_url(site_assets.object_key(bundle, name)) for name, _, _ in files}
    else:
        urls = image_cdn.published_assets()
    for name, mime, body in files:
        if name not in urls:
            continue
        url = urls[name]
        with urlopen(Request(url, headers={"Accept-Encoding": "identity"}), timeout=15) as reply:
            if (reply.status != 200 or reply.geturl() != url or reply.headers.get_content_type() != mime
                    or reply.read(len(body) + 1) != body):
                raise SystemExit(f"CDN content or media type mismatch for {name}.")

    if args.upload:
        receipt = image_cdn.RECEIPT
        previous = json.loads(receipt.read_text()) if receipt.exists() else {}
        data = {"bundle": bundle, "files": hashes, "logos": previous.get("logos", [])}
        if data != previous:
            with tempfile.NamedTemporaryFile("w", dir=receipt.parent, delete=False) as handle:
                json.dump(data, handle, indent=2, sort_keys=True)
                handle.write("\n")
            try:
                os.chmod(handle.name, 0o644)
                os.replace(handle.name, receipt)
            finally:
                Path(handle.name).unlink(missing_ok=True)
    print(f"Verified {len(urls)} public files at {image_cdn.ORIGIN}.")
    pending = sorted(hashes.keys() - urls.keys())
    if pending:
        print("Using the site's existing delivery for changed files: " + ", ".join(pending))


if __name__ == "__main__":
    main()
