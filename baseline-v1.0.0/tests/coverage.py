"""Independent name accounting. Run after check.py audit."""
from pathlib import Path
from collections import Counter
from array import array
import re
assert __debug__
root=Path(__file__).resolve().parent.parent
fresh=root/'fresh'
tests=root/'tests'
reports=root/'reports'
def lines(p):return p.read_text().splitlines()
def pairs(p):return dict(line.split('\t') for line in lines(p))
local=pairs(fresh/'Local.tsv')
assert len(local)==1942
mods={p.stem for p in (root/'proofs').glob('*.lean')}
assert len(mods)==145 and set(local.values())<=mods
raw={str(r[0]):int(r[1]) for r in (s.split('\t') for s in lines(fresh/'Modules.tsv')) if r[0] in mods}
assert sum(raw.values())==1946 and len(raw)==145
assert set(lines(fresh/'Relative-names.txt'))==local.keys()
print('PASS',len(local),'distinct local names replayed over libraries')
cat=lines(reports/'Declarations.tsv')[1:]
byname={n:Path(m).stem for m,k,n in (s.split('\t') for s in cat)}
assert len(cat)==len(byname)==955
assert byname=={n:local[n] for n in byname}
probe=lines(fresh/'logs/declarations.log')
assert {s.split("'")[1] for s in probe}==byname.keys() and len(probe)==len(cat)
assert {s.split()[-1] for s in lines(tests/'declarations.lean') if s.startswith('#print axioms ')}==byname.keys()
for line in probe:
    assert 'does not depend on any axioms' in line or set(line.split('[')[-1][:-1].split(', '))<={'propext','Classical.choice','Quot.sound'},line
print('PASS',len(byname),'named probes and axiom sets')
for m in mods:
    text=(root/'proofs'/(m+'.lean')).read_text()
    assert not re.search(r'\b(sorryAx|sorry|admit|axiom|native_decide|unsafe|partial|run_tac|elab|implemented_by|extern)\b',text)
    log=(fresh/'logs'/(m+'.log')).read_text()
    assert not re.search('sorryAx|error:',log)
    if ': warning:' in log:assert m=='CritMoment' and log.count(': warning:')==2
print('PASS scan of 145 proof sources and 145 compiler logs')
ids={}
def index(n):
    return ids.setdefault(n,len(ids))
graph={}
extra=pairs(tests/'extra.tsv')
assert len(extra)==15
for row in (fresh/'Graph.tsv').open():
    n,m,*d=row.rstrip().split('\t')
    if n in extra:assert extra[n]==m
    if m in mods:assert local[n]==m
    i=index(n)
    assert i not in graph
    graph[i]=array('I',map(index,d))
assert len(graph)==len(ids)==174820 and ids.keys()>=local.keys()|extra.keys()
def reachable(names):
    seen=set()
    pending=[ids[n] for n in names]
    while pending:
        a=pending.pop()
        if a in seen:continue
        seen.add(a)
        pending.extend(graph[a])
    return seen
assert len(reachable(local))==len(graph)
assert sum(map(len,graph.values()))==8427734
print('PASS entire graph reachable, all endpoints present, references counted')
E=reachable(lines(tests/'seeds.txt'))
assert E=={ids[n] for n in lines(fresh/'Empty-names.txt')}
print('PASS exact empty replay set',len(E))
A={n for n,m in local.items() if m in set(lines(tests/'new.txt'))}
assert len(A)==244
relativeonly={n for n in A if ids[n] not in E}
d='ArcCost.Endpoint.MD.'
assert relativeonly=={d+'criticalCount',d+'criticalActual'}
print('New locals outside empty run',sorted(relativeonly))
assert ids['le_of_pow_le_pow_left₀'] in E
print('PASS 242 new locals and the new external lemma in empty run')
heads=[d+'critUniform',d+'criticalCount',d+'criticalResidual',d+'criticalActual',d+'critical34','CriticalLists.uniform','CriticalLists.tensor','ArcCost.Counter.counterexample','ArcCost.Counter.maps_bound','PhysicalReferee.actual','ArcCost.Endpoint.MD.inverse','ArcCost.Endpoint.Wide.inverse','R6Audit.operationalLogLog','IndependentR4.critical34']
def localcounts(s):return Counter(m for n,m in local.items() if ids[n] in s)
columns=[Counter(local.values()),Counter(byname.values()),localcounts(E)]+[localcounts(reachable([n])) for n in heads]
with (fresh/'Coverage.tsv').open('w') as f:
    print('module','raw','distinct and relative','probes','empty kernel',*heads,sep='\t',file=f)
    for m in sorted(mods): print(m,raw[m],*(c[m] for c in columns),sep='\t',file=f)
for file in ('Coverage.tsv','Local.tsv','objects.tsv','logs/CutTerms.log','logs/Statements.log','logs/declarations.log'):
    a=fresh/file
    b=reports/a.name
    if b.exists():assert a.read_bytes()==b.read_bytes(),file
print('PASS module coverage')
