from pathlib import Path
import os
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import re
import shutil
import subprocess
import sys

# Set these variables to fresh, patched source checkouts and a scratch workspace.
workspace = Path(os.environ["SKIRT_PORT_WORKSPACE"]).resolve()
quasi = Path(os.environ["SKIRT_QUASI_RH"]).resolve()
rellich = Path(os.environ["SKIRT_RELLICH"]).resolve()
sources = {"OAI": quasi, "ElevenTwelfths": quasi, "RellichKondrachov": rellich}
port = workspace / "z11"
source_dir = port / "src"
output_dir = port / "lib"
log_dir = port / "logs"
pattern = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+([\w.]+)", re.M)
lean = Path(os.environ.get("SKIRT_LEAN") or shutil.which("lean") or "lean")
env = os.environ.copy()
env["LEAN_PATH"] = os.pathsep.join((str(output_dir), env.get("LEAN_PATH", "")))
env["LEAN_NUM_THREADS"] = "2"

dry_run = "--dry-run" in sys.argv[1:]
done, ordered, dependencies = set(), [], {}

def visit(module):
    if module in done:
        return
    done.add(module)
    relative = Path(*module.split(".")).with_suffix(".lean")
    original = sources[module.split(".")[0]] / relative
    target = source_dir / relative
    if not target.is_file():
        if dry_run:
            target = original
        else:
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(original, target)
    local_deps = {
        dep for dep in pattern.findall(target.read_text(encoding="utf-8-sig"))
        if dep.split(".")[0] in sources
    }
    dependencies[module] = local_deps
    for dep in sorted(local_deps):
        visit(dep)
    ordered.append((module, target, relative.with_suffix(".olean")))

for module in [arg for arg in sys.argv[1:] if arg != "--dry-run"] or ["ElevenTwelfths.Unconditional"]:
    visit(module)
print(f"{len(ordered)} source modules, {sum(p.stat().st_size for _, p, _ in ordered)} bytes", flush=True)
if dry_run:
    sys.exit(0)
env["LEAN_NUM_THREADS"] = "1"
jobs = int(os.environ.get("SKIRT_Z11_BUILD_JOBS", "1"))
entries = {mod: (source, output_dir / rel) for mod, source, rel in ordered}
log_dir.mkdir(parents=True, exist_ok=True)

def build_one(module):
    source, out = entries[module]
    latest_input = max([source.stat().st_mtime_ns] + [
        entries[dep][1].stat().st_mtime_ns for dep in dependencies[module]
    ])
    if out.is_file() and out.stat().st_mtime_ns >= latest_input:
        return True, False, None
    out.parent.mkdir(parents=True, exist_ok=True)
    log = log_dir / (module + ".txt")
    print(f"Checking {module}", flush=True)
    with log.open("wb") as sink:
        result = subprocess.run(
            [lean, "-DautoImplicit=false", "-DmaxHeartbeats=800000", "-DmaxRecDepth=6000",
             "--root=" + str(source_dir), "-o", out, source],
            env=env, cwd=source_dir, stdout=sink, stderr=subprocess.STDOUT, check=False,
        )
    return result.returncode == 0, True, log

remaining, successful, failed, running = set(entries), set(), set(), {}
with ThreadPoolExecutor(max_workers=jobs) as pool:
    while remaining or running:
        for module in entries:
            if len(running) >= jobs:
                break
            if module not in remaining or not dependencies[module] <= successful:
                continue
            remaining.remove(module)
            running[pool.submit(build_one, module)] = module
        if not running:
            break
        settled, _ = wait(running, return_when=FIRST_COMPLETED)
        for future in settled:
            module = running.pop(future)
            ok, rebuilt, log = future.result()
            if ok:
                successful.add(module)
                if rebuilt:
                    print(f"Verified {len(successful)}/{len(entries)}: {module}", flush=True)
            else:
                failed.add(module)
                print(f"Failed: {module}; {log}", flush=True)
                for line in log.read_text(encoding="utf-8", errors="replace").splitlines()[-10:]:
                    print(line, flush=True)

print(f"Verified {len(successful)}, failed {len(failed)}, blocked {len(remaining)}.", flush=True)
if failed or remaining:
    sys.exit(1)

if "ElevenTwelfths.Unconditional" in successful:
    for name in ("EndpointClosure.lean", "SkirtNearFloorCheck.lean"):
        test = Path(__file__).resolve().parent / "lean" / name
        log = log_dir / (name + ".txt")
        print(f"Checking {name}", flush=True)
        with log.open("wb") as sink:
            code = subprocess.run(
                [lean, "-DmaxHeartbeats=1000000", test],
                env=env, cwd=port, stdout=sink, stderr=subprocess.STDOUT, check=False,
            ).returncode
        for line in log.read_text(encoding="utf-8", errors="replace").splitlines()[-12:]:
            print(line, flush=True)
        if code:
            sys.exit(code)

    report = port / "proof-declaration-closure.tsv"
    lines_by_module, no_source = {}, 0
    for row in report.read_text(encoding="utf-8").splitlines():
        if not row.strip():
            continue
        module, _, start, _, end, _ = row.split("	")
        if start == "0":
            no_source += 1
            continue
        lines_by_module.setdefault(module, set()).update(range(int(start), int(end) + 1))
    source_bytes = 0
    for module, linenos in lines_by_module.items():
        path = source_dir.joinpath(*module.split(".")).with_suffix(".lean")
        lines = path.read_bytes().splitlines(keepends=True)
        source_bytes += sum(len(lines[i - 1]) for i in linenos)
    print(f"Recorded declaration lines: {source_bytes} bytes across "
          f"{len(lines_by_module)} modules; {no_source} constants lack source ranges.", flush=True)
