"""Offline fresh baseline + strictly checked 28 additive modules; no downloads.
Run in clean extraction after setting six absolute variables documented in
baseline-v1.0.0/Dependencies.md. Requires Python assertions enabled.
"""
import os,sys,hashlib,subprocess,shutil
from pathlib import Path
assert __debug__
root=Path(__file__).resolve().parent
base=root/'baseline-v1.0.0'
supp=root/'LeanSupplement'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def check_manifest(path):
 for line in path.read_text().splitlines():
  h,name=line.split(maxsplit=1)
  assert sha(path.parent/name.lstrip('*'))==h,name
check_manifest(base/'SHA256SUMS')
check_manifest(supp/'NewSourceSHA256SUMS')
subprocess.run([sys.executable,'-I','-B','-u',str(base/'build.py')],cwd=base,check=True)
def table(p):return {x[0]:x[1:] for x in [line.split('\t') for line in p.read_text().splitlines()]}
assert table(base/'fresh'/'objects.tsv')==table(base/'reports'/'objects.tsv')
fresh=root/'fresh-v2';fresh.mkdir()
for p in supp.glob('*.lean'):shutil.copyfile(p,fresh/p.name)
shutil.copyfile(supp/'replay.py',fresh/'replay.py')
assert len(list(fresh.glob('*.lean')))==28
math=Path(os.environ['MATHLIB_ROOT'])
libs=[fresh,base/'fresh',base/'fresh'/'external',*sorted((math/'.lake/packages').glob('*/.lake/build/lib/lean')),math/'.lake/build/lib/lean']
assert all(x.is_dir() for x in libs)
os.environ['LEAN_PATH']=os.pathsep.join(map(str,libs))
os.environ['PATH']=os.environ['LEAN_BIN']+os.pathsep+os.environ['PATH']
os.environ['LEAN_NUM_THREADS']='1'
subprocess.run([sys.executable,'-I','-B','-u','replay.py'],cwd=fresh,check=True)
