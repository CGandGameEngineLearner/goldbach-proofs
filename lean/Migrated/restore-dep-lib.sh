#!/usr/bin/env bash
# restore-dep-lib.sh -- restore and verify the goldbach-work dependency-library cache.
#
#   ./restore-dep-lib.sh                 # check only, change nothing
#   ./restore-dep-lib.sh --apply         # also create the symlink layout and fetch missing deps
#   ./restore-dep-lib.sh --apply --proxy http://<your-proxy-host>:<port>
#
# What it does
#   1. checks the toolchain (lake on PATH, Lean 4.36.0) and the pinned Mathlib commit;
#   2. checks that the /tmp/goldbach-proofs symlink the traces were recorded under exists;
#   3. checks, for every project, that each dependency of its lake-manifest.json is present
#      at the locked revision, and that the shared package stores are wired up the way the
#      cache was recorded (symlinks / packagesDir);
#   4. with --apply, creates the symlinks and fetches missing dependencies at their locked
#      revisions (git, with retries; a proxy can be given with --proxy);
#   5. finally runs `lake --no-build build <target>` for every project and reports, per
#      project: CACHE HIT / NEEDS INCREMENTAL REBUILD / MISSING DEPENDENCY.
#
# It never builds anything and never deletes anything.

set -u
APPLY=0
PROXY=""
while [ $# -gt 0 ]; do
  case "$1" in
    --apply) APPLY=1 ;;
    --proxy) PROXY="${2:-}"; shift ;;
    -h|--help) sed -n '2,25p' "$0"; exit 0 ;;
    *) echo "unknown argument: $1" >&2; exit 2 ;;
  esac
  shift
done

ROOT=$(cd "$(dirname "$0")/../.." && pwd)      # the worktree root (holds lean/)
LEAN=$ROOT/lean
MIG=$LEAN/Migrated
STORE_A=$LEAN/.lake/packages                                  # shared store A
STORE_B=$MIG/subfish-zhou/goldbach-lean/.lake/packages        # shared store B
EXPECT_LEAN=leanprover/lean4:v4.36.0
EXPECT_MATHLIB=fc4f59e577feb1a4956671bc04ac18aaaf8cd842

ok=0; bad=0
say()  { printf '%s\n' "$*"; }
good() { printf '  ok    %s\n' "$*"; ok=$((ok+1)); }
bad_() { printf '  FAIL  %s\n' "$*"; bad=$((bad+1)); }

# ---------------------------------------------------------------- 1. toolchain
say "== 1. toolchain =="
command -v lake >/dev/null 2>&1 && good "lake found: $(command -v lake)" || bad_ "lake is not on PATH (the first thing to fix)"
if command -v lean >/dev/null 2>&1; then
  v=$(lean --version 2>/dev/null | head -1)
  case "$v" in *4.36.0*) good "lean: $v" ;; *) bad_ "lean is not 4.36.0: $v" ;; esac
else
  bad_ "lean is not on PATH"
fi
for f in "$LEAN/lean-toolchain" "$MIG/lsernau/grh-lean/grh_show_term/lean-toolchain"; do
  [ -f "$f" ] || { bad_ "missing $f"; continue; }
  t=$(tr -d '\r\n' < "$f")
  [ "$t" = "$EXPECT_LEAN" ] && good "$f = $t" || bad_ "$f = $t (expected $EXPECT_LEAN)"
done

# ---------------------------------------------------------------- 2. mathlib pin
say "== 2. pinned Mathlib =="
python3 - "$LEAN" "$MIG" "$EXPECT_MATHLIB" <<'PY'
import json, os, sys
lean, mig, want = sys.argv[1], sys.argv[2], sys.argv[3]
projects = [lean] + [os.path.join(mig, p) for p in (
    "lsernau/grh-lean/grh_show_term", "Visio-Vanitas/buchstab-switching/k2",
    "Visio-Vanitas/buchstab-switching/k3",
    "Visio-Vanitas/buchstab-switching/k4/lean/AllEvenOnePlusFour",
    "calr3/ternary-goldbach", "lixiang90/AnalyticNumberTheory-Lean",
    "subfish-zhou/goldbach-lean", "Adapter", "erh-totally-real",
    "abc/LANA-Project/formal-schemes", "abc/LANA-Project/iut4-sec1",
    "abc/LANA-Project/tate-curves-theta",
    "abc/NanachiKyubey/KirtiJoshi-abc/ArithmeticTeichmullerSpaces")]
for p in projects:
    mf = os.path.join(p, "lake-manifest.json")
    if not os.path.exists(mf):
        print("  --    %s (no manifest)" % os.path.relpath(p, mig)); continue
    m = json.load(open(mf))
    got = next((x.get("rev") for x in m.get("packages", []) if x.get("name") == "mathlib"), None)
    print(("  ok    " if got == want else "  FAIL  ") + "%s mathlib=%s" % (os.path.relpath(p, mig), got))
PY

# ---------------------------------------------------------------- 3. trace path
say "== 3. the path the traces were recorded under =="
if [ -L /tmp/goldbach-proofs ]; then
  t=$(readlink -f /tmp/goldbach-proofs)
  [ "$t" = "$ROOT" ] && good "/tmp/goldbach-proofs -> $t" || bad_ "/tmp/goldbach-proofs -> $t (expected $ROOT)"
elif [ -e /tmp/goldbach-proofs ]; then
  bad_ "/tmp/goldbach-proofs exists but is not a symlink to $ROOT"
else
  if [ $APPLY -eq 1 ]; then
    ln -s "$ROOT" /tmp/goldbach-proofs && good "created /tmp/goldbach-proofs -> $ROOT"
  else
    bad_ "/tmp/goldbach-proofs is missing; 455 of 460 traces in calr3 record it (run with --apply)"
  fi
fi

# ---------------------------------------------------------------- 4. layout
# project | how its packages are wired
say "== 4. package layout =="
link_dir() {  # $1 project  $2 target store
  p=$MIG/$1; [ -e "$p" ] || { bad_ "missing project $1"; return; }
  if [ -L "$p/.lake/packages" ]; then
    [ "$(readlink -f "$p/.lake/packages")" = "$(readlink -f "$2")" ] && good "$1: .lake/packages -> $2" || bad_ "$1: .lake/packages -> $(readlink -f "$p/.lake/packages")"
  elif [ $APPLY -eq 1 ]; then
    mkdir -p "$p/.lake"; ln -sfn "$2" "$p/.lake/packages" && good "$1: linked .lake/packages -> $2"
  else
    bad_ "$1: .lake/packages is not the symlink to $2 (run with --apply)"
  fi
}
for p in abc/LANA-Project/formal-schemes abc/LANA-Project/iut4-sec1 abc/LANA-Project/tate-curves-theta \
         abc/NanachiKyubey/KirtiJoshi-abc/ArithmeticTeichmullerSpaces; do
  link_dir "$p" "$STORE_A"
done
for p in Visio-Vanitas/buchstab-switching/k2 Visio-Vanitas/buchstab-switching/k3 \
         Visio-Vanitas/buchstab-switching/k4/lean/AllEvenOnePlusFour; do
  link_dir "$p" "$STORE_B"
done

# projects whose .lake/packages is a real dir: the nine common deps are symlinks into store A
NINE="mathlib plausible LeanSearchClient importGraph proofwidgets aesop Qq batteries Cli"
for p in calr3/ternary-goldbach lixiang90/AnalyticNumberTheory-Lean erh-totally-real; do
  d=$MIG/$p
  [ -d "$d" ] || continue
  for n in $NINE; do
    if [ -L "$d/.lake/packages/$n" ]; then
      [ "$(readlink -f "$d/.lake/packages/$n")" = "$(readlink -f "$STORE_A/$n")" ] || bad_ "$p: $n -> $(readlink -f "$d/.lake/packages/$n")"
    elif [ $APPLY -eq 1 ]; then
      mkdir -p "$d/.lake/packages"; ln -sfn "$STORE_A/$n" "$d/.lake/packages/$n" && good "$p: linked $n"
    else
      bad_ "$p: $n is not linked to the shared store (run with --apply)"
    fi
  done
done

# ---------------------------------------------------------------- 5. dependencies at their locked revs
say "== 5. dependencies at their locked revisions =="
fetch_at() {  # $1 url  $2 dir  $3 rev
  if [ -d "$2/.git" ]; then
    cur=$(git -C "$2" rev-parse HEAD 2>/dev/null || echo none)
    [ "$cur" = "$3" ] && { good "$(basename "$2") at ${3:0:12}"; return 0; }
    if [ $APPLY -eq 1 ]; then
      [ -n "$PROXY" ] && export https_proxy=$PROXY http_proxy=$PROXY
      git -C "$2" fetch -q --all 2>/dev/null || true
      git -C "$2" checkout -q "$3" 2>/dev/null && { good "$(basename "$2") -> ${3:0:12}"; return 0; }
    fi
    bad_ "$(basename "$2") is at ${cur:0:12}, manifest wants ${3:0:12}"
    return 1
  fi
  if [ $APPLY -eq 1 ]; then
    [ -n "$PROXY" ] && export https_proxy=$PROXY http_proxy=$PROXY
    for i in 1 2 3; do
      git clone -q "$1" "$2" 2>/dev/null && { git -C "$2" checkout -q "$3" 2>/dev/null; good "cloned $(basename "$2") at ${3:0:12}"; return 0; }
      sleep 5
    done
    bad_ "could not clone $1 (tried 3 times). Fallback: download https://github.com/<owner>/<repo>/archive/$3.tar.gz through a proxy, unpack it over $2, and turn the require into a path dependency in lake-manifest.json."
    return 1
  fi
  bad_ "$(basename "$2") is missing (manifest wants ${3:0:12}; run with --apply)"
  return 1
}

check_manifest_deps() {  # $1 project path
  p=$1
  mf=$p/lake-manifest.json
  [ -f "$mf" ] || return 0
  python3 - "$p" "$mf" <<'PY' > /tmp/.rdeps
import json, os, sys
p, mf = sys.argv[1], sys.argv[2]
m = json.load(open(mf))
base = os.path.join(p, m.get("packagesDir", ".lake/packages"))
own = "".join(ch for ch in (m.get("name") or "").lower() if ch.isalnum())
for e in m.get("packages", []):
    # a requirement on the root package itself: lake resolves it to this package
    # (see the comment in ternary-goldbach/lakefile.lean), so there is no directory to check
    if e.get("type") == "git" and own and "".join(ch for ch in e["name"].lower() if ch.isalnum()) == own:
        print("SELF\t%s" % e["name"]); continue
    if e.get("type") == "git":
        print("%s\t%s\t%s" % (e.get("url", ""), os.path.join(base, e["name"]), e.get("rev", "")))
    elif e.get("type") == "path":
        d = e.get("dir", "")
        print("PATH\t%s\t%s" % (os.path.normpath(os.path.join(p, d)), e["name"]))
PY
  while IFS=$'\t' read -r a b c; do
    [ -z "$b" ] && continue
    if [ "$a" = "SELF" ]; then
      good "self requirement $b is resolved by lake to the root package"
    elif [ "$a" = "PATH" ]; then
      [ -d "$b" ] && good "path dep $c present" || bad_ "path dep $c missing at $b"
    else
      fetch_at "$a" "$b" "$c"
    fi
  done < /tmp/.rdeps
}

for p in "$LEAN" "$MIG/lsernau/grh-lean/grh_show_term" \
         "$MIG/Visio-Vanitas/buchstab-switching/k2" "$MIG/Visio-Vanitas/buchstab-switching/k3" \
         "$MIG/Visio-Vanitas/buchstab-switching/k4/lean/AllEvenOnePlusFour" \
         "$MIG/calr3/ternary-goldbach" "$MIG/lixiang90/AnalyticNumberTheory-Lean" \
         "$MIG/subfish-zhou/goldbach-lean" "$MIG/Adapter" "$MIG/erh-totally-real" \
         "$MIG/abc/LANA-Project/formal-schemes" "$MIG/abc/LANA-Project/iut4-sec1" \
         "$MIG/abc/LANA-Project/tate-curves-theta" \
         "$MIG/abc/NanachiKyubey/KirtiJoshi-abc/ArithmeticTeichmullerSpaces"; do
  [ -d "$p" ] || continue
  say "-- $(basename "$p")"
  check_manifest_deps "$p"
done

# ---------------------------------------------------------------- 6. cache state per project
say "== 6. cache state (lake --no-build build <target>) =="
verify() {  # $1 label  $2 dir  $3.. targets
  label=$1; dir=$2; shift 2
  [ -d "$dir" ] || { say "  --    $label (absent)"; return; }
  out=$(cd "$dir" && lake --no-build build "$@" 2>&1); rc=$?
  if [ $rc -eq 0 ]; then
    say "  CACHE HIT              $label"
  elif printf '%s' "$out" | grep -qiE 'package directory not found|failed to fetch|materializing new dependency|is not a git repository'; then
    say "  MISSING DEPENDENCY     $label"
    printf '%s\n' "$out" | grep -iE 'package directory not found|failed to fetch|materializing' | head -2 | sed 's/^/        /'
  else
    say "  NEEDS INCREMENTAL      $label"
    printf '%s\n' "$out" | tail -2 | sed 's/^/        /'
  fi
}
verify "lean (PEqualNP)"                  "$LEAN" PEqualNP
verify "grh_show_term"                    "$MIG/lsernau/grh-lean/grh_show_term"
verify "k2"                               "$MIG/Visio-Vanitas/buchstab-switching/k2"
verify "k3"                               "$MIG/Visio-Vanitas/buchstab-switching/k3"
verify "k4"                               "$MIG/Visio-Vanitas/buchstab-switching/k4/lean/AllEvenOnePlusFour"
verify "calr3/ternary-goldbach"           "$MIG/calr3/ternary-goldbach"
verify "Adapter"                          "$MIG/Adapter"
verify "subfish-zhou/goldbach-lean"       "$MIG/subfish-zhou/goldbach-lean"
verify "lixiang90 AnalyticNumberTheory"   "$MIG/lixiang90/AnalyticNumberTheory-Lean" AnalyticNumberTheory
verify "erh-totally-real"                 "$MIG/erh-totally-real"
verify "abc formal-schemes"               "$MIG/abc/LANA-Project/formal-schemes"
verify "abc iut4-sec1"                    "$MIG/abc/LANA-Project/iut4-sec1"
verify "abc tate-curves-theta"            "$MIG/abc/LANA-Project/tate-curves-theta"
verify "abc ArithmeticTeichmullerSpaces"  "$MIG/abc/NanachiKyubey/KirtiJoshi-abc/ArithmeticTeichmullerSpaces"

say ""
say "checks ok: $ok   failed: $bad"
say ""
say "Acceptance targets (what to build to accept a mathematics library):"
say "  lean (main project)      lake build PEqualNP            # default lake build builds PEqualNP only"
say "  lixiang90                lake build AnalyticNumberTheory  # the default also builds Encyclopedia"
say "  wu2008                   python3 build.py (roots.json)    # lake build answers 'Nothing to build'"
say "  every other project      lake build                       # their defaultTargets"
[ $bad -eq 0 ]
