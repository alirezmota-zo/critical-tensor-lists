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
assert __debug__ and len(sys.argv)==1
subprocess.run([sys.executable,'-I','-B',str(root/'tests/pin.py')],check=True)
scratch=root/'fresh'
scratch.mkdir()
(scratch/'logs').mkdir()
(scratch/'external').mkdir()
for dep in ('Lemmata','OAI','FixedPointTheorems'):
    assert (lib/dep).is_dir()
    (scratch/'external'/dep).symlink_to(lib/dep,target_is_directory=True)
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
v=run([lean,'--version'],'version')
assert '4.34.1' in v.read_text()
deps={k:set(d.split()) for k,d in (x.split('\t') for x in (root/'tests/adjacency.tsv').read_text().splitlines())}
paths={p.stem:p for f in ('proofs',) for p in (root/f).glob('*.lean')}
assert set(paths)==set(deps) and len(paths)==145
for name,p in paths.items():
    assert deps[name]==set(re.findall(r'^import (\w+)$',p.read_text(),re.M))&set(paths),name
    assert not re.search(rb'\b(sorryAx|sorry|admit|axiom|native_decide|unsafe)\b',p.read_bytes()),p
    assert not any((q/(name+'.olean')).exists() for q in libs)
    shutil.copyfile(p,scratch/p.name)
    assert p.read_bytes()==(scratch/p.name).read_bytes()
def build(n):
    log=run([lean,'-j1','-o',n+'.olean',n+'.lean'],n)
    text=log.read_text()
    assert not re.search('sorryAx|error:',text),log
    ws=[s for s in text.splitlines() if ': warning:' in s]
    if n=='CritMoment':
        assert len(ws)==2 and all('not explicitly referenced' in s and 'CritMoment.lean:130:' in s for s in ws),ws
        print('TWO PRESERVED UNUSED-VARIABLE WARNINGS',ws)
    else:assert not ws,ws
    return n
todo=set(paths);done=set();running=set()
with ThreadPoolExecutor(2) as exe:
    while todo or running:
        ready=sorted(n for n in todo if deps[n]<=done)
        for n in ready[:2-len(running)]:
            todo.remove(n)
            running.add(exe.submit(build,n))
        assert running,'import cycle'
        completed,running=wait(running,return_when=FIRST_COMPLETED)
        for f in completed:done.add(f.result())
assert done==set(paths)
with (scratch/'objects.tsv').open('w') as f:
    for n in sorted(paths):
        print(n,*[hashlib.sha256((scratch/(n+ext)).read_bytes()).hexdigest() for ext in ['.lean','.olean']],sep='\t',file=f)
print('PASS clean sources',len(paths))
