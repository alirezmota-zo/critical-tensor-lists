import concurrent.futures, pathlib, re, subprocess, time
p=pathlib.Path('.')
names={f.stem for f in p.glob('*.lean')}
deps={n:{x for x in re.findall(r'^import (\w+)',(p/(n+'.lean')).read_text(),re.M) if x in names} for n in names}
def check(n):
 t=time.monotonic()
 with open(n+'.strict.log','w') as o:
  c=subprocess.run(['lean','-j1','-DwarningAsError=true','-o',n+'.olean',n+'.lean'],stdout=o,stderr=subprocess.STDOUT)
 if c.returncode: raise RuntimeError(n+' strict failed')
 with open(n+'.native.log','w') as o:
  c=subprocess.run(['leanchecker','-v',n],stdout=o,stderr=subprocess.STDOUT)
 if c.returncode: raise RuntimeError(n+' native failed')
 print(n, 'strict/native exit0', round(time.monotonic()-t,2),flush=True)
done=set()
with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
 while done!=names:
  wave=sorted(n for n in names-done if deps[n]<=done)
  if not wave: raise RuntimeError('dependency cycle')
  list(pool.map(check,wave))
  done.update(wave)
print('PASS',len(done),'local modules; existing baseline dependency artifacts reused')
