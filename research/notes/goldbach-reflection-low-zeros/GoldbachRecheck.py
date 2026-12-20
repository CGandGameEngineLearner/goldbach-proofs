"""Build only this packet's Lean sources in a clean temporary directory.

Use within a mathlib project with "lake env python /path/GoldbachRecheck.py",
or specify --lean and --packages explicitly. No network downloads are made.
"""
from pathlib import Path
import argparse
import sys
import subprocess
import tempfile
import hashlib
import re
import os
import shutil

FILES = ('Characters', 'Twist', 'Critical')
MATHLIB = 'fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
LEAN = '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def checked(args, **kwargs):
    p = subprocess.run(args, text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, encoding='utf8', errors='replace',
                       **kwargs)
    if p.returncode:
        print(p.stdout)
        raise SystemExit(f'{Path(args[0]).name} exited with code {p.returncode}')
    return p.stdout.strip()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', default=shutil.which('lean'))
    parser.add_argument('--packages', type=Path,
                        help='a mathlib client project directory .lake/packages')
    args = parser.parse_args()
    if not args.lean:
        raise SystemExit('No Lean executable in PATH. Specify --lean.')
    root = Path(__file__).resolve().parent
    exe = str(Path(args.lean).absolute())
    version = checked([exe, '--version'])
    if '4.36.0' not in version or LEAN not in version:
        raise SystemExit('Wrong Lean toolchain: '+version)
    print(version, flush=True)
    if args.packages:
        pkg = args.packages.resolve()
        libs = [p for p in sorted(pkg.glob('*/.lake/build/lib/lean')) if p.is_dir()]
        mathlib = pkg / 'mathlib'
    else:
        libs = [Path(p).resolve() for p in os.getenv('LEAN_PATH','').split(os.pathsep) if p]
        mathlib = next((p.parents[2] for p in libs
                        if (p/'Mathlib').is_dir() and len(p.parents)>=3), None)
    if not mathlib or not mathlib.is_dir() or not libs:
        raise SystemExit('Supply --packages or run under lake env with a compiled mathlib.')
    rev = checked(['git','-C',str(mathlib),'rev-parse','HEAD'])
    if rev != MATHLIB:
        raise SystemExit('Wrong mathlib revision: '+rev)
    print('Mathlib HEAD',rev,flush=True)
    total = 0
    with tempfile.TemporaryDirectory(prefix='gb-recheck-') as out:
        env = os.environ.copy()
        env['LEAN_NUM_THREADS'] = '1'
        env['LEAN_PATH'] = os.pathsep.join([out]+list(map(str,libs)))
        for short in FILES:
            name = 'Goldbach'+short
            src = root/(name+'.lean')
            code = src.read_text(encoding='utf8')
            targets = re.findall(r'^#print axioms\s+(\S+)',code,flags=re.M)
            if not targets or re.search(
                    r'\b(sorry|admit|unsafe|axiom|native_decide|implemented_by)\b',code):
                raise SystemExit('Inspect the source before building: '+src.name)
            print('\n'+src.name, 'sha256', hashlib.sha256(src.read_bytes()).hexdigest(),flush=True)
            result = checked([exe,'-t1','-M3000','-o',str(Path(out)/(name+'.olean')),src.name],
                             cwd=root,env=env,timeout=180)
            if ('warning:' in result or 'error:' in result or 'sorryAx' in result
                    or not (Path(out)/(name+'.olean')).exists()):
                raise SystemExit(result+'\nCompilation diagnostics detected.')
            records = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", result)
            if [r[0] for r in records] != targets:
                raise SystemExit(result+'\nMissing axiom report for a checked declaration.')
            for label, names in records:
                if not {n.strip() for n in names.split(',')} <= ALLOWED:
                    raise SystemExit('Unexpected axioms for '+label+': '+names)
            print(result)
            print('Exit 0, no warnings. Checked:',len(records),flush=True)
            total += len(records)
    print(f'\nPassed: {len(FILES)} files, {total} printed axiom reports. No nonstandard axioms in these reports.')
    print('These formal checks do not verify the analytic estimates in the Markdown notes.')


if __name__ == '__main__':
    main()
