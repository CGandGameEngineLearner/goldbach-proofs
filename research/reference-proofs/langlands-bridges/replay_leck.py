"""Fresh Leck verification, with only the locked Mathlib environment as baseline."""

import hashlib
import json
import os
from pathlib import Path
import subprocess


def digest(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def replay(work, modules, env, jobs):
    roots = [Path(p) for p in env['LEAN_PATH'].split(os.pathsep)[1:] if Path(p).is_dir()]
    prefix = Path(subprocess.check_output(['lean', '--print-prefix'], text=True).strip())
    roots = list(dict.fromkeys([*roots, prefix / 'lib/lean']))
    roots = [p for p in roots if p.is_relative_to(Path('.lake/packages').resolve()) or p == prefix / 'lib/lean']
    if not any((p / 'Mathlib.olean').is_file() for p in roots):
        raise ValueError('Missing Mathlib baseline')
    identity = hashlib.sha256()
    for i, root in enumerate(roots):
        for part in sorted(root.rglob('*.olean*')):
            if part.name.endswith(('.olean', '.olean.server', '.olean.private')):
                identity.update(f'{i}/{part.relative_to(root)}\0{digest(part)}\n'.encode())
    entries = []
    for name, src in sorted(modules.items()):
        obj = src.with_suffix('.olean')
        parts = [obj, obj.with_suffix('.olean.server'), obj.with_suffix('.olean.private')]
        entries.append(dict(name=name, path=str(obj), sha256=[digest(p) for p in parts if p.is_file()]))
    baseline = dict(modules=['Mathlib'], search_path=list(map(str, roots)), identity=identity.hexdigest())
    prepared = dict(targets=sorted(modules), modules=entries, baseline=baseline)
    (work / 'prepared.json').write_text(json.dumps(prepared), encoding='utf-8')
    subprocess.run(['leck', 'verify', '--prepared', 'prepared.json', '--fresh', '--artifact-dir',
                    str(work / 'records'), f'-j{jobs}', '-t1'], cwd=work, env=env, check=True)
