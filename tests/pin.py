from pathlib import Path
import hashlib,os
from collections import Counter
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
roots={k:Path(os.environ[k]).resolve() for k in ('LEAN_BIN','MATHLIB_ROOT','OAI_LIB','OAI_SRC','FIXED_SRC','LEMMATA_SRC')}
roots['LEAN_ROOT']=roots['LEAN_BIN'].parent
counts=Counter()
seen=set()
for line in Path(__file__).with_name('inputs.tsv').read_text().splitlines():
    k,rel,h=line.split('\t')
    target=roots[k]/rel
    assert target not in seen and digest(target)==h,(k,rel)
    seen.add(target)
    counts[k]+=1
assert len(seen)==59710
print('PASS pinned Lean executables and all external inputs',len(seen),counts)
