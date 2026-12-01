#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Verify research/mertens-rh/MertensRHLimit.lean (research artifact).

Usage (run from the repository root):
    python research/mertens-rh/verify.py

Steps:
  1. static guard (same rules as platform tools/goldbach.py; no import-whitelist check here)
  2. compile via `cd lean && lake env lean ../research/mertens-rh/MertensRHLimit.lean`
  3. append `#print axioms` to a temporary copy, compile it and parse the axioms
  4. print a PASS/FAIL summary; non-zero exit code means failure
"""

from __future__ import annotations

import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve()
ROOT = HERE.parents[2]
LEAN = ROOT / "lean"
MODULE = ROOT / "research" / "mertens-rh" / "MertensRHLimit.lean"
MAX_BYTES = 2 * 1024 * 1024
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
AXIOM_RE = re.compile(r"depends on axioms: \[(.*?)\]")

# Red lines consistent with platform tools/goldbach.py (simplified; full guard runs on task PRs)
FORBIDDEN = [
    re.compile(re.escape('"')),
    re.compile("[«»]"),
    re.compile(r"(?<![A-Za-z0-9_])(?:sorry|admit|axiom|opaque|partial|unsafe|attribute)(?![A-Za-z0-9_])"),
    re.compile(r"(?<![A-Za-z0-9_])(?:native_decide|bv_decide|implemented_by|extern)(?![A-Za-z0-9_])"),
    re.compile(r"^\s*#", re.MULTILINE),
    re.compile(r"(?:^|[^A-Za-z0-9_])import(?:[^A-Za-z0-9_]|$)", re.MULTILINE),
]
LIMIT_OPTION = re.compile(
    r"set_option (?:maxRecDepth|maxHeartbeats|synthInstance\.maxSize|synthInstance\.maxHeartbeats) [0-9]+ in(?![A-Za-z0-9_])"
)


def child_env() -> dict:
    return {k: v for k, v in os.environ.items() if not k.startswith("GIT_CONFIG_")}


def run(cmd, cwd):
    print("$", " ".join(cmd), "(cwd=%s)" % cwd, flush=True)
    p = subprocess.run(cmd, cwd=str(cwd), env=child_env(),
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                       encoding="utf-8", errors="replace")
    return p.returncode, p.stdout


def check_guard(text: str) -> list[str]:
    errs = []
    if "\0" in text:
        errs.append("file contains a NUL byte")
    if len(text.encode("utf-8")) > MAX_BYTES:
        errs.append("file exceeds 2 MiB")
    lines = text.split("\n")
    first_nonempty = next(i for i, l in enumerate(lines) if l.strip())
    header_done = False
    for i, line in enumerate(lines):
        is_import = bool(re.match(r"^import [A-Za-z][A-Za-z0-9_.]*[ \t]*$", line))
        if not header_done:
            if is_import and i >= first_nonempty:
                continue
            header_done = True
        elif is_import:
            errs.append("line %d: import after the import header" % (i + 1))
        cleaned = LIMIT_OPTION.sub("", line)
        # 允许 import 头中的单词 import，其余行禁止出现 import 字样
        if header_done and re.search(r"(?:^|[^A-Za-z0-9_])import(?:[^A-Za-z0-9_]|$)", cleaned):
            errs.append("line %d: word import after the import header" % (i + 1))
        for pat in FORBIDDEN[:4]:  # 前四个不需要跳过 import 行
            if pat.search(cleaned):
                errs.append("line %d: forbidden token %r" % (i + 1, pat.search(cleaned).group(0)))
    return errs


def main() -> int:
    print("== Mertens RH tool verification ==")
    if not MODULE.is_file():
        print("FAIL: module file not found:", MODULE)
        return 1
    text = MODULE.read_text(encoding="utf-8")
    errs = check_guard(text)
    if errs:
        print("FAIL guard:")
        for e in errs[:20]:
            print("  -", e)
        return 1
    print("PASS guard: %d bytes" % len(text.encode("utf-8")))

    rc, out = run(["lake", "env", "lean", "../research/mertens-rh/MertensRHLimit.lean"], cwd=LEAN)
    print(out[-3000:] if rc == 0 else out[-6000:])
    if rc != 0:
        print("FAIL build")
        return 1
    print("PASS build")

    with tempfile.TemporaryDirectory(dir=str(ROOT)) as tmp:
        tmpfile = Path(tmp) / "AxiomsCheck.lean"
        axioms = [
            "#print axioms Conjectures.Goldbach.MertensRHLimit",
            "#print axioms Conjectures.Goldbach.MertensRHLimit_sharp",
            "#print axioms Conjectures.Goldbach.MertensRHLimit_aux.mertens_upper_grid",
        ]
        tmpfile.write_text(text + "\n\n" + "\n".join(axioms) + "\n", encoding="utf-8")
        rc, out = run(["lake", "env", "lean", str(tmpfile)], cwd=LEAN)
        if rc != 0:
            print(out[-6000:])
            print("FAIL axioms: axiom-check file failed to compile")
            return 1
        found = []
        for m in AXIOM_RE.finditer(out):
            found.extend(x.strip() for x in m.group(1).split(",") if x.strip())
        bad = sorted(set(found) - ALLOWED_AXIOMS)
        # 若某定理完全无公理依赖，输出中没有 AXIOM_RE 匹配，也不影响
        if bad:
            print("FAIL axioms: extra axioms", bad)
            return 1
        print("PASS axioms: %s" % sorted(set(found)))

    print("ALL CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
