"""Replay validators in a disposable SQLite fixture, without an HTTP client or server."""
from contextlib import closing
from hashlib import sha256
import json
import sys
from tempfile import TemporaryDirectory

PINS = {
    "goldbach-web/deploy/web": "ca81c5a85a22132966b2e4603c0ef9fb2a177cb4257172365071ade1255fc7a0",
    "goldbach-proofs-cli/goldbach_cli": "304e49fc5f33e3f5c79050ef6048490aab3e61e44eb7c4b36ecd31a62f52890b",
    "goldbach-proofs-cli/.agents/skills/goldbach-research-loop/scripts": "2e6d911ece4ffcb272bf43768f41ebe06a7e4c12748904d1d53124b56eb81119",
}
DESK = "collatz"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def guard(event, args):
    if event.startswith(("socket.", "subprocess.", "os.spawn", "os.system")):
        raise RuntimeError("offline replay disallows " + event)


def check_code(root):
    for path, expected in PINS.items():
        base = root / path
        h = sha256()
        for f in sorted(base.rglob("*.py"), key=lambda p: p.relative_to(base).as_posix()):
            h.update(f.relative_to(base).as_posix().encode() + b"\0")
            h.update(sha256(f.read_bytes().replace(b"\r\n", b"\n")).digest())
        require(h.hexdigest() == expected, "missing or different upstream Python source tree: " + path)


def snapshot(store, policy, profile, catalogue):
    # Restore the visible identity/hash index only. No desk launch or remote API calls.
    db = store._conn
    db.execute("""INSERT INTO desks(slug,title_zh,title_en,description_zh,description_en,
        created_at,updated_at,visibility) VALUES (:slug,:title_zh,:title_en,:description_zh,
        :description_en,:created_at,:updated_at,:visibility)""", profile)
    db.execute("""INSERT INTO desk_profiles(slug,question_zh,question_en,formula,summary_zh,
        summary_en,background_zh,background_en,materials_json,origin,updated_at)
        VALUES (:slug,:question_zh,:question_en,:formula,:summary_zh,:summary_en,
        :background_zh,:background_en,:materials_json,:origin,:updated_at)""",
        {**profile, "materials_json": json.dumps(profile["materials"])})
    for r in profile["routes"]:
        db.execute("""INSERT INTO routes(desk,id,title_zh,title_en,description_zh,description_en,
            feeds_json,status,created_at) VALUES (:desk,:id,:title_zh,:title_en,:description_zh,
            :description_en,:feeds_json,:status,:created_at)""", {**r, "feeds_json": json.dumps(r["feeds"])})
    for gap in catalogue["gaps"]:
        mod, path = policy.proof_location(DESK, gap["id"])
        db.execute("""INSERT INTO tasks(id,desk,module,file,statement,statement_sha256,status,
            opened_at,created_at,updated_at) VALUES (?,?,?,?,'',?,?,0,0,0)""",
            (gap["id"], DESK, mod, path, gap["statement_sha256"], "proved" if gap["proved"] else "open"))


def verify(root, profile, catalogue, routes, patch, batches, info, research_loop=False):
    check_code(root)
    sys.dont_write_bytecode = True
    sys.addaudithook(guard)
    sys.path[:0] = [str(root / "goldbach-web/deploy"), str(root / "goldbach-proofs-cli")]
    from goldbach_cli.desks import validate_task_batch
    from web.control_plane import policy
    from web.control_plane.store import PlatformStore

    if research_loop:
        sys.path.insert(0, str(root / "goldbach-proofs-cli/.agents/skills/goldbach-research-loop/scripts"))
        import task_contract
        from mols_release_gate import compare_task
        task_contract.validate_dependencies([r for b in batches for r in b["tasks"]])

    with TemporaryDirectory(dir=root, prefix="offline-") as temp, closing(PlatformStore(temp)) as store:
        with store._tx():
            snapshot(store, policy, profile, catalogue)
        if patch is not None:
            require(set(patch) == {"materials"}, "unsafe profile patch")
            before = store.get_desk(DESK)
            result = store.update_desk(DESK, patch, actor_handle="offline", is_admin=False)
            require(result["materials"] == patch["materials"], "materials changed on readback")
            for key in before.keys() - {"updated_at", "materials"}:
                require(result[key] == before[key], "desk field changed on readback: " + key)
        for r in routes:
            args = {k: v for k, v in r.items() if k != "id"}
            result = store.upsert_route(**args, route_id=r["id"], actor_handle="offline", is_admin=False)
            require(result["status"] == "approved" and all(result[k] == v for k, v in r.items()),
                    "route changed on readback: " + r["id"])
        approved = {r["id"] for r in store.list_routes(desk=DESK)}
        for batch in batches:
            rows, errors = validate_task_batch(batch["desk"], batch["tasks"], seen_route_ids=approved)
            require(not errors and rows == batch["tasks"], "CLI validation failed: " + repr(errors))
            if research_loop:
                require(len(rows) <= 10, "research-loop batch size exceeds 10")
                task_contract.validate_dependencies(rows)
                for row in rows:
                    try:
                        task_contract.validate_row(row)
                    except ValueError as exc:
                        raise ValueError(row["id"] + ": " + str(exc)) from exc
            with store._tx():
                frozen = store._validate_task_batch_locked(DESK, rows, is_admin=False)
                if research_loop:
                    for row, draft in zip(rows, frozen):
                        compare_task(row, draft)
                rechecked = store._validate_task_batch_locked(DESK, frozen, is_admin=False, checked_draft=True)
                require(rechecked == frozen, "server revalidation changed a draft")
                # Model the previous batch as available to the next one, without a CI job.
                store._insert_validated_tasks_locked(DESK, frozen, author_handle="offline")
            for row in rows:
                tid = row["id"]
                got = store.get_task(tid)
                if research_loop:
                    compare_task(row, got)
                require(got["challenge_only"] == row.get("challenge_only", False), tid + ": challenge mismatch")
                template = store.prepare_task_target(tid, can_view_reserve=True)["template"]
                expected = f"import Mathlib\n\ntheorem {got['module']} : ({row['statement']}) := by\n  sorry\n"
                require(template == expected, tid + ": unexpected template")
                for k, v in row.items():
                    require(got[k] == v, f"{tid}: upstream projection changed {k}")
                for k in ("statement_sha256", "module", "file"):
                    require(got[k] == info[tid][k], f"{tid}: upstream disagrees on {k}")
                require(got["points_base"] == row.get("points_base", 1), tid + ": points mismatch")
                info[tid]["offline_readiness"] = got["readiness"]
        require(store._conn.execute("SELECT count(*) FROM jobs").fetchone()[0] == 0, "unexpected queued work")
    return {"status": "PASS_LOCAL_SQLITE_REPLAY", "web": "5be853de0718fe5c6d8b3d656c21b3d262b5a56d",
            "cli": "b1fbb99f813fec3f30d1f605a0c7559e19a4cf5e", "cli_version": "2.13.0",
            "web_policy": policy.POLICY_VERSION, "new_routes": len(routes), "batches": len(batches),
            "materials_patch": bool(patch), "task_readbacks": len(info), "jobs": 0,
            "research_loop_structural": "PASS" if research_loop else "NOT_RUN",
            "research_loop_release": "NOT_REVIEWED",
            "scope": "Public Collatz snapshot, synthetic SQLite only. No remote call or Lean verification."}
