
"""Replay the sealed P114 source payload, one Lean process at a time."""
import argparse, ctypes, hashlib, json, os, pathlib, re, shutil, subprocess, time
P=pathlib.Path
root=P(__file__).resolve().parent
read=lambda path:json.loads(path.read_bytes())
def digest(path):
    with path.open('rb') as f:
        h=hashlib.sha256()
        while b:=f.read(1<<20):h.update(b)
        return h.hexdigest()
def verify():
    want={rel:h for h,rel in (line.split('  ',1) for line in (root/'SOURCE.sha256').read_text(encoding='ascii').splitlines())}
    have={p.relative_to(root).as_posix() for p in root.rglob('*') if p.is_file()}-{'SOURCE.sha256'}
    assert have==set(want), (have-set(want),set(want)-have)
    for rel,h in want.items():
        assert digest(root/rel)==h, rel
    return want
def head(dir):
    return subprocess.check_output(['git','-C',str(dir),'rev-parse','HEAD'],text=True).strip()
def commit_memory():
    if os.name!='nt':return None
    class Info(ctypes.Structure):
        _fields_=[('length',ctypes.c_uint32),('load',ctypes.c_uint32)]+[(key,ctypes.c_uint64) for key in ('total_phys','available_phys','total_page','available_page','total_virtual','available_virtual','extended')]
    obj=Info();obj.length=ctypes.sizeof(obj)
    if ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(obj)):
        return obj.available_phys,obj.available_page
parser=argparse.ArgumentParser()
parser.add_argument('--verify-only',action='store_true')
parser.add_argument('--lean')
parser.add_argument('--packages',type=P)
parser.add_argument('--output',type=P)
parser.add_argument('--seconds',type=int,default=900)
parser.add_argument('--modules',type=int)
parser.add_argument('--per-file-seconds',type=int,default=600)
parser.add_argument('--resume',action='store_true')
a=parser.parse_args()
want=verify()
print('SOURCE payload exact',len(want),'files',flush=True)
if a.verify_only:raise SystemExit(0)
assert a.lean and a.packages and a.output
assert 5<=a.seconds<=36000 and 5<=a.per_file_seconds<=1800
out=a.output.resolve(); assert out!=root and root not in out.parents
if a.resume:assert (out/'identity.json').is_file()
else:out.mkdir(parents=True,exist_ok=False)
order=read(root/'build-order.json')
pins=read(root/'packages.lock.json')
deps=[]
for name in sorted(pins, key=str.lower):
    pkg=a.packages.resolve()/name
    assert head(pkg)==pins[name]['rev'],(pkg,head(pkg),pins[name])
    obj=pkg/'.lake/build/lib/lean'; assert obj.is_dir(),obj
    deps.append(str(obj))
version=subprocess.check_output([a.lean,'--version'],text=True).strip()
assert 'version 4.36.0' in version,version
identity=dict(version=version, lean_sha256=digest(P(shutil.which(a.lean) or a.lean)),source_manifest_sha256=digest(root/'SOURCE.sha256'),pins=pins,dependencies=deps)
identity_path=out/'identity.json'
if a.resume:assert read(identity_path)==identity
else:identity_path.write_text(json.dumps(identity,indent=2),encoding='utf-8')
objects=out/'objects';objects.mkdir(exist_ok=True)
logs=out/'logs';logs.mkdir(exist_ok=True)
receipt=out/'passed.jsonl'
rows=[json.loads(line) for line in receipt.read_text(encoding='utf-8').splitlines()] if receipt.exists() else []
for i,row in enumerate(rows):
    module=order[i]; rel=module.replace('.','/')+'.lean'
    assert row['module']==module and row['source']==want[rel] and row['object']==digest(objects/(module.replace('.','/')+'.olean'))
assert [r['module'] for r in rows]==order[:len(rows)]
env=os.environ.copy()
env['LEAN_PATH']=os.pathsep.join([str(objects),*deps])
env.pop('LEAN_SRC_PATH',None)
creationflags=getattr(subprocess,'BELOW_NORMAL_PRIORITY_CLASS',0)
flags=['-j1','--tstack=131072','-DautoImplicit=false','-DrelaxedAutoImplicit=false','-DwarningAsError=true']
start=time.monotonic()
with (out/'worker.lock').open('x',encoding='ascii') as lock:
    lock.write(str(os.getpid())+'\n');lock.flush()
    try:
        frontier=len(rows)
        for i,module in enumerate(order[frontier:],start=frontier):
            remaining=a.seconds-(time.monotonic()-start)
            ram=commit_memory()
            if remaining<6 or a.modules is not None and i-frontier>=a.modules or (ram and min(ram)<5<<30):
                print(f'PAUSED after {i}/{len(order)}; next {module}; available RAM/commit {ram}',flush=True);break
            if shutil.disk_usage(out).free <20<<30:
                print(f'PAUSED after {i}/{len(order)}: available disk below 20 GiB',flush=True);break
            rel=module.replace('.','/')+'.lean'
            obj=objects/(module.replace('.','/')+'.olean');obj.parent.mkdir(parents=True,exist_ok=True)
            log=logs/(module+f'.{time.time_ns()}.log')
            t=time.monotonic()
            print(f'[{i+1}/{len(order)}] {module}',flush=True)
            try:
                with log.open('xb') as f:
                    result=subprocess.run([a.lean,*flags,'-o',str(obj),rel],env=env,cwd=root,stdout=f,stderr=subprocess.STDOUT,timeout=min(remaining,a.per_file_seconds),creationflags=creationflags)
            except subprocess.TimeoutExpired:
                print(f'PAUSED compile timeout at {module}; see {log.name}',flush=True);break
            if result.returncode or not obj.is_file() or not obj.stat().st_size:
                print(f'FAILED {module} exit {result.returncode}; see {log.name}',flush=True)
                raise SystemExit(1)
            if module=='IndependentAudit':
                audit=log.read_text(encoding='utf-8')
                pairs=re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]",audit,re.M)
                assert 'verified literal frozen proposition by definitional equality' in audit
                assert len(pairs)==2 and {n for n,_ in pairs}=={'movan_p114_exact','Conjectures.Erdos.P114'}
                assert all({item.strip() for item in aa.split(',')}=={'propext','Classical.choice','Quot.sound'} for _,aa in pairs)
            row=dict(module=module,source=want[rel],object=digest(obj),log=log.name,log_sha256=digest(log),seconds=round(time.monotonic()-t,3))
            with receipt.open('a',encoding='utf-8',newline='\n') as f:f.write(json.dumps(row)+'\n')
        else:
            print('COMPLETE: strict isolated replay of exact candidate sources + real frozen type and axiom check; reused only pinned third-party dependency cache',flush=True)
    finally:
        lock.close()
        (out/'worker.lock').unlink()

