#!/usr/bin/env python3
"""Report accounts with extra participating organizations, before or after migration."""

import argparse
import json
import sqlite3
from contextlib import closing
from pathlib import Path

from sponsors import submitter_profiles


def duplicate_report(db):
    columns = {row[1] for row in db.execute("PRAGMA table_info(sponsor_logos)")}
    if not columns:
        raise ValueError("数据库中没有 sponsor_logos 表，请检查数据库路径。")
    participant = "WHERE kind='participant'" if "kind" in columns else ""
    nickname = "owner_name" if "owner_name" in columns else "''"
    accounts = {}
    extra_count = 0
    for owner, nickname, ident, name, state, extra in db.execute(f"""
        WITH candidates AS (
            SELECT owner,{nickname} AS nickname,id,name,state,
                   MAX(id) OVER (PARTITION BY owner) AS current_id,
                   COUNT(*) OVER (PARTITION BY owner) AS applications
            FROM sponsor_logos {participant}
        )
        SELECT owner,nickname,id,name,state,id<>current_id AS extra FROM candidates
        WHERE applications>1 ORDER BY owner,extra,id
    """):
        account = accounts.setdefault(owner, {"uid": owner, "nickname": None, "application_count": 0,
                                              "status_counts": {}, "units": []})
        if nickname and not account["nickname"]:
            account["nickname"] = nickname
        account["application_count"] += 1
        counts = account["status_counts"]
        counts[state] = counts.get(state, 0) + 1
        account["units"].append({"id": ident, "name": name, "state": state, "keep": not extra})
        extra_count += extra

    missing_names = [owner for owner, account in accounts.items() if not account["nickname"]]
    for owner, profile in submitter_profiles(db, missing_names).items():
        accounts[owner]["nickname"] = profile[0] or None
    return {"duplicate_account_count": len(accounts), "extra_unit_count": extra_count,
            "accounts": list(accounts.values())}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("database", type=Path, help="Path to contributor-links.sqlite3")
    args = parser.parse_args()
    try:
        uri = args.database.resolve().as_uri() + "?mode=ro"
        with closing(sqlite3.connect(uri, uri=True)) as db:
            db.execute("BEGIN")
            report = duplicate_report(db)
    except (sqlite3.Error, ValueError) as exc:
        parser.exit(1, f"{exc}\n")
    print(json.dumps(report, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
