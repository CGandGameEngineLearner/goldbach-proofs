"""Read the optional local module-to-SHA-256 index used by the offline tools."""

import hashlib
import json
import re


def _unique_modules(pairs):
    # JSON escapes have been decoded, but repeated names have not yet been lost.
    modules = {}
    for name, digest in pairs:
        if name in modules:
            raise ValueError(f"Duplicate module in verified imports: {name!r}")
        modules[name] = digest
    return modules


def load_verified(path):
    raw = path.read_bytes()
    index = json.loads(raw, object_pairs_hook=_unique_modules)
    if not isinstance(index, dict) or any(
            not isinstance(value, str) or not re.fullmatch("[0-9a-f]{64}", value)
            for value in index.values()):
        raise ValueError("Expected a JSON object mapping module names to lowercase SHA-256")
    return index, hashlib.sha256(raw).hexdigest()
