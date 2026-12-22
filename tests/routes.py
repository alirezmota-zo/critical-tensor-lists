"""Trace theorem dependencies in the tables emitted by tests/Graph.lean.
Usage: python3 -I -B tests/routes.py fresh/Graph.tsv
"""
from pathlib import Path
from collections import Counter
import sys
data=Path(sys.argv[1])
g={}
owner={}
for row in data.open():
    n,m,*d=row.rstrip().split('\t')
    assert n not in g
    owner[n]=m;g[n]=d
def reach(n):
    seen=set();todo=[n]
    while todo:
        a=todo.pop()
        if a in seen:continue
        seen.add(a);todo.extend(g[a])
    return seen
w='ArcCost.Endpoint.Wide.'
e='ArcCost.Endpoint.'
p=e+'Physical.'
a='R6Audit.'
roots=[w+n for n in ['stoppedCover','pointTilt','shells','shiftedUpper','window','squareWindow','witnessLaw','witnessDrop','sharpness','physical','inverse','boundedInverse','logSlope','tensorCount','operational']]+[a+n for n in ['clipSizes','printedScalar','lowerRetained','oneNonzero','operationalLogLog','deepCounts','rateDeep']]+[p+n for n in ['bounded6','surplus6','critical6','polynomial6','implementation6','tensorSizes_eq','exactPower6']]+[e+'tiny6','IndependentR4.critical34']
check={w+'window':[w+'pointTilt',w+'stoppedCover',w+'shells',a+'lowerRetained'],w+'squareWindow':[],w+'sharpness':[w+'witnessDrop',w+'shiftedUpper'],w+'physical':[w+'combine',a+'lowerRetained',w+'pointTilt'],w+'tensorCount':[p+'tensorSizes_eq',w+'physical'],w+'operational':[w+'inverse',w+'physical',p+'implementation6'],w+'logSlope':[w+'physical'],a+'operationalLogLog':[p+'implementation6',p+'logLog6']}
d=e+'MD.'
roots += [d+n for n in ['law','physical','sharp','tensorCount','operational','inverse','transition','example34','universal','cancelled','signs','scalar','upperNet','pointTilt','sumBound','upperBound','lowerBound','arcData','budgetData','physicalD_ratio','coeff34']]
check.update({
 d+'law':[d+n for n in ['lowerBound','scalar','upperNet','upperBound','pointTilt','sumBound','nearOptimal','pressureGrid','dense','Fit.admissible']],
 d+'physical':[d+'arcData',d+'law'],
 d+'sharp':[d+'physical',d+'positive'],
 d+'tensorCount':[d+'law',p+'tensorSizes_eq'],
 d+'operational':[d+'law',p+'implementation6',d+'inversion'],
 d+'inverse':[d+'physical',d+'inversion',p+'invert6'],
 d+'transition':[d+'physical',d+'crossover',p+'invert6'],
 d+'example34':[d+'physical',d+'coeff34'],
 d+'universal':[d+'transition',d+'budgetData',d+'budgetRatio'],
 d+'cancelled':[d+'universal'],
 d+'signs':[d+'universal']
})
t='CriticalLists.'
c='ArcCost.Counter.'
f='PhysicalReferee.'
roots += [t+'tail',t+'uniform',t+'tensor',c+'counterexample',c+'scheme_iff_maps',c+'maps_bound',c+'term_bound',c+'no_single',f+'clippedCount',f+'calibration',f+'actual',f+'recenter','ArcCost.operational',p+'attainmentAndThreshold',d+'positive']
check.update({
 t+'uniform':[t+'tail',w+'window',d+'law'],
 t+'tensor':[t+'uniform',p+'tensorSizes_eq',a+'clipSizes'],
 c+'maps_bound':[c+'scheme_iff_maps',c+'term_bound'],
 c+'term_bound':[c+'sum_cut',c+'target_cut',c+'source_cut'],
 c+'counterexample':['ArcCost.operational',c+'impossible',c+'no_slow',c+'term_bound',c+'covers',c+'cost'],
 f+'actual':[d+'universal',d+'signs',p+'implementation6'],
 f+'clippedCount':[a+'clipSizes',d+'physical'],
 f+'calibration':[d+'physicalD_ratio'],
 f+'recenter':[d+'budgetLog']
})
rd=d+'Refined.'
roots += [d+n for n in ['critLower','critCover','critUpper','critUniform','critInvert','criticalResidual','criticalActual','criticalCount','critical34','critAnti','critPush','CritLow.physicalTrial','GridParams.trimCross','Refined.Tip.kernelBound','Refined.threeKernels','Refined.acceptsOne','CritInv.probeSpec']]
check.update({
 d+'critLower':[d+n for n in ['CritLow.physicalTrial','CritLow.varyingGrid','CritLow.sharpTrial','dense']],
 d+'critCover':[d+n for n in ['trimmedNet','GridParams.trimCross','GridParams.trimBuild','trimRise']],
 d+'critUpper':[d+'critCover',d+'critAnti',d+'critPush',rd+'threeKernels',rd+'acceptsOne',rd+'Tip.kernelBound'],
 d+'critUniform':[d+'critLower',d+'critUpper'],
 d+'criticalResidual':[d+'critInvert',d+'critLower',d+'critUpper',p+'invert6'],
 d+'criticalActual':[d+'criticalResidual',p+'implementation6'],
 d+'criticalCount':[d+'critUniform',p+'tensorSizes_eq'],
 d+'critical34':[d+'criticalResidual']
})
print('claim','closure','OAI','Mathlib','axioms','required links',sep='\t')
for n in roots:
    seen=reach(n)
    c=Counter(owner[t].split('.')[0] for t in seen)
    required=check.get(n,[])
    assert set(required)<=seen,(n,set(required)-seen)
    if n in [w+'operational',w+'tensorCount',a+'operationalLogLog',d+'tensorCount',d+'operational']:assert c['OAI']>76000
    if n in [d+'criticalResidual',d+'critical34',d+'critUniform',t+'uniform',w+'window',w+'sharpness',w+'inverse',d+'physical',d+'law',d+'universal']:assert not c['OAI']
    print(n,len(seen),c['OAI'],c['Mathlib'],','.join(sorted(seen&{'propext','Quot.sound','Classical.choice'})),','.join(required),sep='\t')
