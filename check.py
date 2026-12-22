"""Offline Lean source replay, bounded at two processes of one thread each."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor,wait,FIRST_COMPLETED
import threading
lock=threading.Lock()
import os,shutil,subprocess,time,sys,re,hashlib,shlex
os.umask(0o077)
root=Path(__file__).resolve().parent
bindir=Path(os.environ['LEAN_BIN']).resolve()
lib=Path(os.environ['OAI_LIB']).resolve()
math=Path(os.environ['MATHLIB_ROOT']).resolve()
lean=str(bindir/'lean')
assert __debug__
os.environ['PATH']=str(bindir)+os.pathsep+os.environ.get('PATH','')
mode=sys.argv[1] if len(sys.argv)==2 else 'audit'
assert mode in ('audit','full','probes','graph','native','relative','empty','census','reject')
scratch=root/'fresh'
tests=root/'tests'
sources={p.stem:p for p in (root/'proofs').glob('*.lean')}
assert len(sources)==145
names=sorted(sources)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
for row in (scratch/'objects.tsv').read_text().splitlines():
    n,h,o=row.split('\t')
    assert sha(sources[n])==sha(scratch/(n+'.lean'))==h and sha(scratch/(n+'.olean'))==o
reference=root/'reports'/'objects.tsv'
if reference.exists():assert reference.read_bytes()==(scratch/'objects.tsv').read_bytes()
for dep in ('Lemmata','OAI','FixedPointTheorems'):
    assert (scratch/'external'/dep).resolve()==(lib/dep).resolve()
libs=[scratch,scratch/'external',*sorted((math/'.lake/packages').glob('*/.lake/build/lib/lean')),math/'.lake/build/lib/lean']
assert all(p.is_dir() for p in libs)
os.environ['LEAN_PATH']=os.pathsep.join(map(str,libs))
os.environ['LEAN_NUM_THREADS']='1'
print('LEAN_PATH',os.environ['LEAN_PATH'],flush=True)
def run(cmd,id,input=None,wd=scratch):
    start=time.strftime('%FT%TZ',time.gmtime())
    log=scratch/'logs'/(id+'.log')
    with lock:print('START',start,shlex.join(cmd),'cwd',wd,'input',input,flush=True)
    with log.open('wb') as out:
        r=subprocess.run(cmd,cwd=wd,stdout=out,stderr=subprocess.STDOUT,input=input.read_bytes() if input else None)
    with lock:print('EXIT',r.returncode,id,time.strftime('%FT%TZ',time.gmtime()),flush=True)
    if r.returncode:
        print(log.read_text()[-2000:])
        raise RuntimeError(id)
    return log
v=run([lean,'--version'],'version-'+mode)
assert '4.34.1' in v.read_text()

def requested(stage):return mode in ('audit','full',stage)
def leanrun(file,args,log):
    return run([lean,'-j1','--run',str(tests/file),*args],log).read_text()
def checkaxioms(r):
    assert set(re.findall(r'^AXIOM \S+ (\S+)$',r,re.M))=={'propext','Classical.choice','Quot.sound'}
    assert 'skipped 0' in r and 'UNSAFE OR PARTIAL' not in r
if requested('probes'):
    for n in ['Statements','declarations','CutTerms']:
        p=run([lean,'-j1','--stdin'],n,tests/(n+'.lean'))
        assert not re.search('sorryAx|warning:|error:',p.read_text())
        ref=root/'reports'/p.name
        if ref.exists():assert p.read_bytes()==ref.read_bytes()
if requested('census'):
    print(leanrun('Census.lean',names,'census'))
if requested('reject'):
    cmd=[lean,'-j1','--stdin']
    print('START',shlex.join(cmd),'input',tests/'Mutations.lean.txt','cwd',scratch)
    diagnostic=subprocess.run(cmd,input=(tests/'Mutations.lean.txt').read_bytes(),stdout=subprocess.PIPE,stderr=subprocess.STDOUT,cwd=scratch)
    print('EXPECTED REJECTION EXIT',diagnostic.returncode)
    (scratch/'logs/negative.log').write_bytes(diagnostic.stdout)
    assert diagnostic.returncode==1
    assert [s for s in diagnostic.stdout.decode().splitlines() if 'error:' in s]==['<stdin>:8:41: error: Type mismatch','<stdin>:13:4: error: Type mismatch']
if requested('graph'):
    r=leanrun('Graph.lean',names,'graph')
    checkaxioms(r)
    print(r)
if requested('relative'):
    upstream=(tests/'imports.txt').read_text().splitlines()
    r=leanrun('Relative.lean',upstream+names,'relative')
    assert 'PASS all local' in r
    print(r)
if mode in ('native','full'):
    requested_modules=names if mode=='full' else ['CritAccept','CritValid','CritResult','CritActual','CritTensor']
    r=run([str(bindir/'leanchecker'),'-v',*requested_modules],'native').read_text()
    assert set(l.split()[-1] for l in r.splitlines() if l.startswith('replaying '))==set(requested_modules)
if requested('empty'):
    if mode=='full':
        r=leanrun('Closure.lean',names,'empty')
    else:
        seeds=(tests/'seeds.txt').read_text().splitlines()
        seeds=set(seeds)
        mods=set()
        for line in (scratch/'Graph.tsv').open():
            n,m,*d=line.rstrip().split('\t')
            if n in seeds:mods.add(m)
        (scratch/'Seeds.txt').write_text('\n'.join(sorted(seeds))+'\n')
        (scratch/'SeedMods.txt').write_text('\n'.join(sorted(mods))+'\n')
        r=leanrun('ReplaySeeds.lean',names,'empty')
    checkaxioms(r)
    assert 'CLOSURE REPLAY PASS' in r
    print(r)
print('PASS',mode)
