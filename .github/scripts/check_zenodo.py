"""Check a daily Goldbach source release against its public Zenodo record."""
import argparse
import json
import re
import time
from urllib.error import HTTPError, URLError
from urllib.parse import urlencode
from urllib.request import Request, urlopen

CONCEPT = "25247742"
REPO = "CGandGameEngineLearner/goldbach-proofs"
BASE = "https://zenodo.org/api/records"
HEADERS = {"User-Agent": "GoldbachProofs-archive-check/1.0"}


def find_archive(tag):
    if not re.fullmatch(r"daily-\d{4}-\d{2}-\d{2}(?:-[a-z0-9-]+)?", tag):
        raise ValueError("Unexpected release tag")
    query = urlencode({
        "q": f'conceptrecid:{CONCEPT} AND metadata.version:"{tag}"',
        "all_versions": 1,
        "size": 25,
    })
    with urlopen(Request(f"{BASE}?{query}", headers=HEADERS), timeout=30) as response:
        records = json.load(response)["hits"]["hits"]
    for row in records:
        if str(row.get("conceptrecid")) != CONCEPT or row["metadata"].get("version") != tag:
            continue
        if not any(x.get("identifier") == f"https://github.com/{REPO}/tree/{tag}"
                   for x in row["metadata"].get("related_identifiers", [])):
            raise ValueError(f"Zenodo record {row['id']} has no matching GitHub source")
        key = f"{REPO}-{tag}.zip"
        archive = next((f for f in row["files"] if f["key"] == key), None)
        # Even the first daily snapshot exceeded 800 MB. Reject small error pages
        # before requesting a four-byte sample from the actual deposit.
        if archive is None or archive["size"] < 1024 * 1024:
            raise ValueError(f"Absent or undersized ZIP in https://zenodo.org/records/{row['id']}")
        url = f"{BASE}/{int(row['id'])}/files/{key}/content"
        headers = {**HEADERS, "Range": "bytes=0-3", "Accept-Encoding": "identity"}
        with urlopen(Request(url, headers=headers), timeout=45) as download:
            if download.read(4) != b"PK\x03\x04":
                raise ValueError(f"Invalid ZIP signature for {tag}")
        return f"https://zenodo.org/records/{row['id']} ({archive['size']} bytes)"
    return None


def wait_for_archive(tag, attempts):
    for i in range(attempts):
        try:
            result = find_archive(tag)
            if result:
                print(f"{tag}: {result}", flush=True)
                return
            reason = "not indexed yet"
        except (HTTPError, URLError, TimeoutError) as exc:
            reason = str(exc)
        print(f"{tag}: {reason} ({i + 1}/{attempts})", flush=True)
        if i + 1 < attempts:
            time.sleep(60)
    raise SystemExit(f"Cannot confirm {tag} on Zenodo. Check the release webhook and deposit.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tag")
    parser.add_argument("--attempts", type=int, default=1)
    args = parser.parse_args()
    wait_for_archive(args.tag, args.attempts)
