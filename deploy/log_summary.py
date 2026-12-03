"""Summarise the hourly event log written by eventlog.py.

Usage: python3 deploy/log_summary.py [LOG_DIR] [--hours N] [--since EPOCH] [--json]

LOG_DIR defaults to $STATE_DIRECTORY/logs. Prints totals, a per-kind and per-status
breakdown, and the most frequent errors for the requested window.
"""

import argparse
import json
import os
import sys
import time
from collections import Counter
from pathlib import Path


def parse_args(argv):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("log_dir", nargs="?", help="event log directory (default: $STATE_DIRECTORY/logs)")
    parser.add_argument("--hours", type=float, help="only include the last N hours")
    parser.add_argument("--since", type=float, help="only include events at or after this Unix timestamp")
    parser.add_argument("--top", type=int, default=10, help="how many error groups to list (default: 10)")
    parser.add_argument("--json", action="store_true", help="print JSON instead of text")
    return parser.parse_args(argv)


def read_events(directory, since=None):
    files = sorted(Path(directory).glob("events-*.jsonl"))
    for path in files:
        try:
            # errors="replace": a truncated write can leave invalid bytes mid-file, and a
            # decode error here would abort the whole summary.
            with open(path, encoding="utf-8", errors="replace") as handle:
                for number, line in enumerate(handle, 1):
                    line = line.strip()
                    if not line:
                        continue
                    try:
                        record = json.loads(line)
                    except ValueError:
                        yield {"at": None, "kind": "unparsable", "message": f"{path.name}:{number}"}
                        continue
                    if since is not None and isinstance(record.get("at"), (int, float)) and record["at"] < since:
                        continue
                    yield record
        except OSError as error:
            yield {"at": None, "kind": "unreadable", "message": f"{path.name}: {error}"}


def summarise(records, top):
    kinds, statuses, messages, paths = Counter(), Counter(), Counter(), Counter()
    total = 0
    first = last = None
    for record in records:
        total += 1
        at = record.get("at")
        if isinstance(at, (int, float)):
            first = at if first is None else min(first, at)
            last = at if last is None else max(last, at)
        kinds[record.get("kind") or "unknown"] += 1
        if record.get("status") is not None:
            statuses[str(record["status"])] += 1
        if record.get("kind") in ("error", "exception", "unparsable", "unreadable"):
            label = record.get("error") or record.get("message") or "?"
            messages[label.split("\n")[0][:200]] += 1
        if record.get("path"):
            paths[record["path"]] += 1
    return {
        "total": total,
        "first_at": first,
        "last_at": last,
        "by_kind": dict(kinds.most_common()),
        "by_status": dict(statuses.most_common()),
        "top_errors": dict(messages.most_common(top)),
        "top_paths": dict(paths.most_common(top)),
    }


def render(summary, directory):
    lines = [f"event log: {directory}", f"events: {summary['total']}"]
    if summary["first_at"] is not None:
        span = summary["last_at"] - summary["first_at"]
        lines.append(f"window: {time.strftime('%Y-%m-%d %H:%M:%S', time.gmtime(summary['first_at']))} UTC"
                     f" -> {time.strftime('%Y-%m-%d %H:%M:%S', time.gmtime(summary['last_at']))} UTC"
                     f" ({span / 3600:.2f} h)")
    for title, key in (("by kind", "by_kind"), ("by status", "by_status"),
                       ("top errors", "top_errors"), ("top paths", "top_paths")):
        entries = summary[key]
        if not entries:
            continue
        lines.append(f"\n{title}:")
        width = max(len(name) for name in entries)
        lines.extend(f"  {name:<{width}}  {count}" for name, count in entries.items())
    if summary["total"] == 0:
        lines.append("\nno events in the selected window")
    return "\n".join(lines)


def main(argv=None):
    args = parse_args(argv if argv is not None else sys.argv[1:])
    directory = args.log_dir or os.path.join(os.environ.get("STATE_DIRECTORY", "."), "logs")
    since = args.since
    if args.hours is not None:
        since = max(since or 0, time.time() - args.hours * 3600)
    if not Path(directory).is_dir():
        print(f"no such log directory: {directory}", file=sys.stderr)
        return 2
    summary = summarise(read_events(directory, since), args.top)
    print(json.dumps(summary, ensure_ascii=False, indent=2) if args.json else render(summary, directory))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
