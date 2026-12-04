"""Authorize a formal proof and durably record the kernel result."""

import json
import logging
import os
import re
import subprocess
from contextlib import contextmanager, nullcontext
from pathlib import Path
from urllib.error import HTTPError, URLError

import failure_archive
import submission_queue
import verify_proof
from desk_outbox import enqueue, initialize
from desk_verdict import (
    DeskRefused,
    DeskUnavailable,
    RETRY_HTTP_CODES,
    authorize,
    precheck,
    report_diagnostic,
    report_kernel_verified,
    report_moderation,
)
from event_jobs import desk_run_id
from github_revision import REPO, StaleDelivery, pull_request
from prepare_proof import ProofRefused, prepare, prepare_bundle
from verify_proof import (
    ProofRejected,
    classify_kproof_rejection,
    grh_reached,
    is_kproof_limit_fallback,
    verify,
)

COMMENT_COMMAND = re.compile(r"/goldbach-check (L-[a-z0-9]+(?:-[a-z0-9]+)*)")
BUNDLE_TRIGGER = re.compile(r"bundle:(?:fast|slow):([0-9a-f]{40})(?::retry:[0-9]+)?")


def source_verify(*args, **kwargs):
    # Existing executors can replace the legacy hook. An explicitly selected
    # source engine must own this job and its receipt on the selected node.
    if os.environ.get("GOLDBACH_SOURCE_JUDGE", "checklemma") == "checklemma":
        return verify(*args, **kwargs)
    return verify_proof.verify(*args, **kwargs)


BYPASSED_GUARD_PATTERNS = (
    re.compile(r'^line \d+: ".*" is not allowed in a proof file\b'),
    re.compile(r'^line \d+: the word "import" after the import lines\b'),
    re.compile(r"^the file holds (?:control|invisible|no theorem|a NUL byte)\b"),
    re.compile(r"^the file is not UTF-8 text\b"),
)


def is_bypassed_local_guard(reason):
    text = str(reason or "").strip()
    return any(pattern.search(text) for pattern in BYPASSED_GUARD_PATTERNS)


def _safe_desk_call(fn, *args, **kwargs):
    try:
        return fn(*args, **kwargs)
    except Exception:
        logging.warning("Auxiliary Desk callback failed", exc_info=True)
        return None


def record_refusal(db, job_id, reason):
    if reason in ("Task desk refused authorization: gap_already_proved",
                  "Task desk refused authorization: submission_superseded"):
        with db:
            submission_queue.initialize(db)
            db.execute("INSERT OR IGNORE INTO proof_skips(job_id,reason) VALUES(?,?)",
                       (job_id, reason.rsplit(": ", 1)[1]))
        raise submission_queue.SubmissionSkipped(reason)
    with db:
        if not db.in_transaction:
            db.execute("BEGIN IMMEDIATE")
        if submission_queue.skipped(db, job_id):
            raise submission_queue.SubmissionSkipped("A newer upload already retired this job")
        db.execute("""CREATE TABLE IF NOT EXISTS proof_refusals (
            job_id INTEGER PRIMARY KEY, reason TEXT NOT NULL
        )""")
        db.execute("INSERT OR IGNORE INTO proof_refusals VALUES (?, ?)", (job_id, str(reason)))
    failure_archive.note("refused", reason=failure_archive.private_text(reason))


@contextmanager
def source_slot(db, job_id, base, work, gap, budget, slow_slots, grh_slots, *, fast=False,
                throttled=False, throttled_slots=None, cancelled=None):
    grh = grh_reached(work)
    if budget is not None:
        with db:
            submission_queue.initialize(db)
            db.execute("INSERT OR REPLACE INTO proof_weights VALUES(?,?,?)", (job_id, str(base.resolve()), 3 if grh else 1))
        with budget.slot(grh, gap, fast=fast, throttled=throttled, cancelled=cancelled):
            yield
    else:
        # Standalone replay callers may supply their own admission contexts.
        lane = None if fast else (throttled_slots if throttled and throttled_slots is not None else slow_slots)
        with lane or nullcontext(), (grh_slots if grh else None) or nullcontext():
            yield


def precheck_bundle(db, job_id, run_id, head, ticket, desk_url, secret):
    if ticket.get("shared_rewards") is True and desk_url:
        from event_jobs import deliver_reward_receipt
        from desk_verdict import signed_request
        try:
            deliver_reward_receipt(db, job_id, lambda action, payload: signed_request(
                desk_url.rstrip("/") + "/" + action, secret, json.dumps(payload).encode()))
        except HTTPError as error:
            if error.code == 429 or error.code in RETRY_HTTP_CODES:
                raise DeskUnavailable("Waiting to register the shared-reward receipt") from error
            raise
        except (URLError, TimeoutError) as error:
            raise DeskUnavailable("Waiting to register the shared-reward receipt") from error
    return precheck(desk_url, secret, pr=0, head=head, handle=ticket["handle"], gap=ticket["gap"], run_id=run_id)


def prequalify_replacement(db, job_id, head, work, base, bundles, desk_url, secret, retire):
    """Run only the ordinary Desk and source guards, without binding a run or starting Lean."""
    folder = Path(bundles) / head
    ticket = json.loads((folder / "ticket.json").read_bytes())
    run_id = desk_run_id(db, job_id)
    try:
        if not precheck_bundle(db, job_id, run_id, head, ticket, desk_url, secret):
            return
        prepare_bundle(folder, base, work)
    except (DeskRefused, ProofRefused):
        # The normal job still owns its refusal, diagnostic and bundle. Stop probing it.
        with db:
            db.execute("UPDATE submission_revisions SET qualified=-1 WHERE head=? AND qualified=0", (head,))
        return
    retire(submission_queue.qualify(db, job_id, head, ticket))


def _judge_bundle(db, job_id, run_id, head, work, base, toolchain, ownership_check, *,
                  desk_url, secret, submissions_dir, kproof_worker, slow_slots,
                  throttled_slots, on_container, cancelled, grh_slots=None, on_bundle=None,
                  source_budget=None, retire_bundles=None):
    bundle_dir = Path(submissions_dir) / head
    if not bundle_dir.is_dir():
        reason = f"Missing private submission bundle directory for {head}"
        record_refusal(db, job_id, reason)
        raise ProofRefused(reason)
    ticket = json.loads((bundle_dir / "ticket.json").read_text(encoding="utf-8"))
    handle = ticket["handle"]
    github_uid = ticket.get("github_uid")
    gap_hint = ticket["gap"]

    prechecked = False
    if desk_url:
        try:
            prechecked = precheck_bundle(db, job_id, run_id, head, ticket, desk_url, secret)
        except DeskRefused as error:
            reason = f"Task desk refused authorization: {error}"
            record_refusal(db, job_id, reason)
            _safe_desk_call(report_diagnostic, desk_url, secret, gap=gap_hint, head=head, diagnostic=reason)
            failure_archive.remove_bundle(bundle_dir)
            raise ProofRefused(reason) from None

    try:
        file = prepare_bundle(bundle_dir, base, work)
        failure_archive.prepared(work)
    except ProofRefused as error:
        reason = str(error)
        record_refusal(db, job_id, reason)
        if desk_url:
            if is_bypassed_local_guard(reason):
                _safe_desk_call(
                    report_moderation, desk_url, secret,
                    kind="tamper", handle=handle, github_uid=github_uid,
                    gap=gap_hint, head=head, detail=f"Guard violation in private bundle: {reason}",
                )
            else:
                _safe_desk_call(
                    report_diagnostic, desk_url, secret,
                    gap=gap_hint, head=head, diagnostic=f"REFUSED: {reason}",
                )
        failure_archive.remove_bundle(bundle_dir)
        raise

    gap = (work / "gap.id").read_text().strip()
    statement = (work / "statement.txt").read_bytes()
    kind = (work / "task.kind").read_text().strip()
    module = (work / "pr.module").read_text().strip()
    if on_bundle is not None:
        on_bundle(handle, gap, head)

    def select_revision():
        if retire_bundles is not None:
            retired = submission_queue.qualify(db, job_id, head, ticket)
            retire_bundles(retired)
            if submission_queue.skipped(db, job_id):
                raise submission_queue.SubmissionSkipped("A newer eligible upload replaced this submission")

    def bind_run():
        try:
            authorize(desk_url, secret, pr=0, head=head, handle=handle, gap=gap,
                      run_id=run_id, statement=statement, kind=kind, module=module)
        except DeskRefused as error:
            reason = f"Task desk refused authorization: {error}"
            record_refusal(db, job_id, reason)
            if desk_url:
                _safe_desk_call(report_diagnostic, desk_url, secret, gap=gap, head=head, run_id=run_id, diagnostic=reason)
            failure_archive.remove_bundle(bundle_dir)
            raise ProofRefused(reason) from None
        if not prechecked:
            select_revision()

    if prechecked:
        select_revision()

    stage1_passed = False
    fast_track = False
    throttled = bool(ticket.get("throttled"))
    has_kproof = (work / "proof.kproof").is_file()
    failure_archive.note("kproof", present=has_kproof, enabled=kproof_worker is not None)
    early_binding = has_kproof and kproof_worker is not None
    if early_binding:
        bind_run()
        kproof_fallback = False
        try:
            def dependency_slot():
                return source_slot(db, job_id, base, work, gap, source_budget, slow_slots, grh_slots,
                                   fast=not throttled, throttled=throttled, cancelled=cancelled)

            kproof_worker.verify_kproof(file, work, base / "lean", toolchain, ownership_check,
                                        dependency_slot=dependency_slot if source_budget else None,
                                        on_container=on_container, cancelled=cancelled)
        except ProofRejected as err:
            reason = str(err)
            if is_kproof_limit_fallback(reason):
                failure_archive.note("kproof_fallback", reason=failure_archive.private_text(reason))
                logging.warning(
                    "Stage-1 KProof hit decoder limit for %s (%s); falling back to clean-room source verification: %s",
                    module, head[:12], reason,
                )
                kproof_fallback = True
            else:
                enqueue(db, {"lemma_id": gap, "kind": kind, "module": module, "head_sha": head,
                             "verdict": "REJECTED", "manifest": None, "run_id": run_id, "run_attempt": 1})
                failure_archive.rejected("kproof", err)
                if desk_url:
                    if classify_kproof_rejection(reason) == "tamper":
                        _safe_desk_call(
                            report_moderation, desk_url, secret,
                            kind="tamper", handle=handle, github_uid=github_uid,
                            run_id=run_id, gap=gap, head=head, detail=reason,
                        )
                    else:
                        _safe_desk_call(
                            report_diagnostic, desk_url, secret,
                            gap=gap, head=head, run_id=run_id, diagnostic=reason,
                        )
                failure_archive.remove_bundle(bundle_dir)
                return run_id
        finally:
            if not ticket.get("shared_rewards"):
                (bundle_dir / "proof.kproof").unlink(missing_ok=True)
            (work / "proof.kproof").unlink(missing_ok=True)

        if not kproof_fallback:
            if submission_queue.skipped(db, job_id):
                raise submission_queue.SubmissionSkipped("A newer upload replaced this KProof")
            stage1_passed = True
            failure_archive.note("kproof_passed")
            if desk_url:
                kv = _safe_desk_call(report_kernel_verified, desk_url, secret, run_id=run_id, gap=gap, head=head)
                if isinstance(kv, dict) and kv.get("throttled"):
                    throttled = True
            fast_track = not throttled
    else:
        (work / "proof.kproof").unlink(missing_ok=True)

    def finish(verdict, manifest):
        enqueue(db, {"lemma_id": gap, "kind": kind, "module": module, "head_sha": head,
                     "verdict": verdict, "manifest": manifest, "run_id": run_id, "run_attempt": 1})

    with source_slot(db, job_id, base, work, gap, source_budget, slow_slots, grh_slots,
                     fast=fast_track, throttled=throttled, throttled_slots=throttled_slots, cancelled=cancelled):
        if not early_binding:
            bind_run()
        try:
            manifest = source_verify(file, work, base / "lean", toolchain, ownership_check,
                              on_container=on_container, cancelled=cancelled)
        except ProofRejected as err:
            finish("REJECTED", None)
            failure_archive.rejected("source", err)
            reason = str(err)
            if desk_url:
                if stage1_passed:
                    is_resource = (
                        reason.startswith("REJECTED (timeout):")
                        or reason.startswith("REJECTED (memory):")
                        or reason.startswith("REJECTED (fsize):")
                        or reason.startswith("REJECTED (compiler-abort):")
                    )
                    if is_resource:
                        mod = _safe_desk_call(
                            report_moderation, desk_url, secret,
                            kind="stage2_resource_limit", handle=handle, github_uid=github_uid,
                            run_id=run_id, gap=gap, head=head,
                            detail=f"{reason} (Stage-1 KProof passed, Stage-2 clean-room limit exceeded)",
                        )
                        if isinstance(mod, dict):
                            note = f"{reason}\nModeration: strike {mod.get('strikes')}/5 ({mod.get('action')})."
                            _safe_desk_call(
                                report_diagnostic, desk_url, secret,
                                gap=gap, head=head, run_id=run_id, diagnostic=note,
                            )
                    else:
                        _safe_desk_call(
                            report_moderation, desk_url, secret,
                            kind="tamper", handle=handle, github_uid=github_uid,
                            run_id=run_id, gap=gap, head=head,
                            detail=f"Source/KProof mismatch: Stage-1 passed but Stage-2 failed with: {reason}",
                        )
                else:
                    _safe_desk_call(
                        report_diagnostic, desk_url, secret,
                        gap=gap, head=head, run_id=run_id, diagnostic=reason,
                    )
            failure_archive.remove_bundle(bundle_dir)
        except (ValueError, OSError, subprocess.SubprocessError) as err:
            if desk_url:
                detail = getattr(err, "private_diagnostic", None) or type(err).__name__
                _safe_desk_call(
                    report_diagnostic, desk_url, secret,
                    gap=gap, head=head, run_id=run_id,
                    diagnostic=(
                        f"INFRASTRUCTURE ERROR: clean-room verification did not complete "
                        f"({detail}); no strike was recorded."
                    ),
                )
            raise
        else:
            finish("ACCEPTED", manifest)
            if desk_url:
                _safe_desk_call(
                    report_diagnostic, desk_url, secret,
                    gap=gap, head=head, run_id=run_id,
                    diagnostic="ACCEPTED: authoritative clean-room Lean verification succeeded; publishing to main.",
                )

    return run_id


def judge(db, app, job_id, work, base, toolchain, ownership_check, *, desk_url, secret,
          on_revision=None, on_container=None, cancelled=None,
          submissions_dir=None, kproof_worker=None, slow_slots=None, throttled_slots=None,
          grh_slots=None, on_bundle=None, source_budget=None, retire_bundles=None):
    row = db.execute(
        "SELECT sha,pr,trigger FROM ci_jobs WHERE id=? AND kind='authoritative'", (job_id,),
    ).fetchone()
    if row is None:
        raise ValueError("Expected a queued authoritative job")
    head, pr, trigger = row

    run_id = desk_run_id(db, job_id)
    initialize(db)
    previous = db.execute(
        "SELECT delivered FROM desk_outbox WHERE run=? AND attempt=1", (run_id,),
    ).fetchone()
    if previous is not None:
        return run_id
    if reason := submission_queue.skipped(db, job_id):
        raise submission_queue.SubmissionSkipped(reason[0])

    bundle_match = BUNDLE_TRIGGER.fullmatch(trigger or "")
    if pr == 0 and bundle_match is not None:
        if bundle_match.group(1) != head:
            raise ValueError("Bundle trigger submission ID does not match job head")
        if ":retry:" not in trigger and submission_queue.exists(db, "reward_intake"):
            canonical = db.execute("SELECT job_id FROM reward_intake WHERE submission=?", (head,)).fetchone()
            if canonical and canonical[0] != job_id:
                with db:
                    submission_queue.initialize(db)
                    db.execute("INSERT OR IGNORE INTO proof_skips(job_id,reason) VALUES(?,'duplicate_submission')", (job_id,))
                raise submission_queue.SubmissionSkipped("Repeated dispatch of an existing upload")
        resolved_submissions = submissions_dir or os.environ.get("GOLDBACH_SUBMISSIONS_DIR")
        if not resolved_submissions:
            raise ValueError("Private bundle submission directory is not configured")
        return _judge_bundle(
            db, job_id, run_id, head, work, base, toolchain, ownership_check,
            desk_url=desk_url, secret=secret, submissions_dir=resolved_submissions,
            kproof_worker=kproof_worker, slow_slots=slow_slots,
            throttled_slots=throttled_slots,
            on_container=on_container, cancelled=cancelled,
            grh_slots=grh_slots, on_bundle=on_bundle, source_budget=source_budget, retire_bundles=retire_bundles,
        )

    if not trigger.isascii() or not trigger.isdecimal() or int(trigger) < 1:
        raise ValueError("Expected a GitHub comment ID")

    comment = None
    if app is not None and desk_url:
        comment = app.request("GET", f"{REPO}/issues/comments/{trigger}")
        initial_pull = pull_request(app, pr)
        if initial_pull["state"] == "open" and initial_pull["head"]["sha"] != head:
            if on_revision is not None:
                on_revision(pr, initial_pull["head"]["sha"])
            raise StaleDelivery("The PR revision changed before desk authorization")
        if initial_pull["state"] != "open":
            raise StaleDelivery("The PR revision changed before desk authorization")
        initial_handle = initial_pull["user"]["login"]
        command_match = COMMENT_COMMAND.fullmatch((comment.get("body") or "").strip())
        if (comment["issue_url"] != f"https://api.github.com{REPO}/issues/{pr}"
                or comment["user"]["type"] != "User"
                or comment["user"]["login"].casefold() != initial_handle.casefold()
                or command_match is None):
            raise StaleDelivery("The PR author did not authorize this proof and gap")
        if on_revision is not None:
            on_revision(pr, head)
        try:
            precheck(desk_url, secret, pr=pr, head=head, handle=initial_handle,
                     gap=command_match.group(1), run_id=run_id)
        except DeskRefused as error:
            reason = f"Task desk refused authorization: {error}"
            record_refusal(db, job_id, reason)
            raise ProofRefused(reason) from None

    try:
        file = prepare(app, pr, head, base, work)
        failure_archive.prepared(work)
    except ProofRefused as error:
        record_refusal(db, job_id, str(error))
        raise
    gap = (work / "gap.id").read_text().strip()
    statement = (work / "statement.txt").read_bytes()
    prepared_base = json.loads((work / "pr.json").read_text(encoding="utf-8"))["base"]
    if comment is None:
        comment = app.request("GET", f"{REPO}/issues/comments/{trigger}")
    pull = pull_request(app, pr)
    current_base = pull["base"]
    if (pull["state"] != "open" or pull["head"]["sha"] != head
            or any(current_base[field] != prepared_base[field] for field in ("sha", "ref"))
            or current_base["repo"]["full_name"] != prepared_base["repo"]["full_name"]):
        if pull["state"] == "open" and pull["head"]["sha"] != head and on_revision is not None:
            on_revision(pr, pull["head"]["sha"])
        raise StaleDelivery("The PR revision changed before desk authorization")
    handle = pull["user"]["login"]
    if (comment["issue_url"] != f"https://api.github.com{REPO}/issues/{pr}"
            or comment["user"]["type"] != "User"
            or comment["user"]["login"].casefold() != handle.casefold()
            or comment["body"].strip() != f"/goldbach-check {gap}"):
        raise StaleDelivery("The PR author did not authorize this proof and gap")
    kind = (work / "task.kind").read_text().strip()
    module = (work / "pr.module").read_text().strip()
    with source_slot(db, job_id, base, work, gap, source_budget, slow_slots, grh_slots, cancelled=cancelled):
        try:
            authorize(desk_url, secret, pr=pr, head=head, handle=handle, gap=gap,
                      run_id=run_id, statement=statement, kind=kind, module=module)
        except DeskRefused as error:
            reason = f"Task desk refused authorization: {error}"
            record_refusal(db, job_id, reason)
            raise ProofRefused(reason) from None
        try:
            manifest = source_verify(file, work, base / "lean", toolchain, ownership_check,
                              on_container=on_container, cancelled=cancelled)
        except ProofRejected as err:
            failure_archive.rejected("source", err)
            verdict, manifest = "REJECTED", None
        else:
            verdict = "ACCEPTED"
    enqueue(db, {"lemma_id": gap, "kind": kind, "module": module, "head_sha": head,
                 "verdict": verdict, "manifest": manifest, "run_id": run_id, "run_attempt": 1})
    return run_id
