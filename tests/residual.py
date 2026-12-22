"""Independent finite diagnostics for §9. No high-dimensional count or optimum is evaluated."""
from decimal import Decimal as D, localcontext, ROUND_FLOOR, ROUND_CEILING
from collections import Counter
import sys
assert __debug__
def probe(a,b,z,prec):
    with localcontext() as ctx:
        ctx.prec=prec
        u=D(2).ln()
        P=D(a+b)
        g=D(abs(a-b))
        xi=2*z*P/g
        c=(4+(xi/z)**2)/(2*xi*P)
        h=2*c/(xi*P)
        q=c*(1-1/(2*u))
        k=2*q*c-h
        B=(3*c).sqrt()
        lam=2*u*B
        A=(c*(38*u-11)-13*u*h/c)/3
        rho=lam/(2*u*A.sqrt())
        c0=1/(2*A.sqrt())
        assert A>0 and k>0 and 0<h<c*c/2
        assert abs(rho**2*(38*u-11-13*u*g*g/(P*P+g*g))-9)<D('1e-120')
        J=2+20*c/q.sqrt()+130*k*c/q**2
        def var(t,tau):
            alpha=tau-2*q*u*t
            beta=u*t*(c-q)
            assert alpha<=0 and beta>=0
            return alpha**2-10*alpha*beta+33*beta**2
        A0,A1,A2=13*k/B**2,13*k/q,26*k/q/B
        HF=var(3/B,D(0))/u
        L=HF+A1
        tau=(2*u-D('1.5'))*c/B
        assert abs(var(1/B,tau)+2*B*tau+u*A0-A)<D('1e-115')
        assert u*A0<A and HF>0
        floors=[]
        result=Counter()
        for power in [24,60,120,240,480]:
            m=D(2)**power
            logm=m.ln()
            t0=(m*logm).sqrt()
            K=int((rho*t0).to_integral_value(rounding=ROUND_FLOOR))
            floors.append(K)
            loss=logm/2+u*min(2*int(m),K)
            assert 0<=rho*t0-K<1
            for jump in [-3,0,3]:
                X=(loss-logm.ln()/4+jump)/lam
                if power>=240:
                    assert X>=1 and X**5<=m**3
                    delta=A*X*X/m+logm.ln()/4-X.ln()/2+c0.ln()/2
                    assert abs(delta)<D('1e-21'),delta
                result['floor probes']+=1
            for x in [D(1),m.sqrt(),m**(D(3)/5)]:
                d,Y=x/m,x*x/m
                assert d*Y**2<=1+D('1e-120')
                for j in [D(0),D(1),D(2),D(7),int(1/d),m]:
                    tr=lambda y:y*y/(1+(d*y)**2)
                    assert -D('1e-90')<=d*(tr(j+1)-tr(j))<=1+D('1e-90')
                    assert tr(j)<=D(j)**2 and D(j)**2-tr(j)<=d*d*D(j)**4+D('1e-45')
                    result['trim probes']+=1
                for v in [B,max(q.sqrt(),B-L*d/2),max(q.sqrt(),B-L*d),max(q.sqrt(),B-2*L*d),q.sqrt()]:
                    r=max(D(0),(2*x*v-13*k*Y/v**2-J).to_integral_value(rounding=ROUND_CEILING))
                    if v==B:
                        t,tau1,H,J1,F=0,0,-A0,J,0
                        result['capped']+=1
                    elif B-v<=L*d:
                        t,tau1,H,J1,F=1/B,tau,-A0,J+L**2/B+A2*L,-tau*(1+J+2*L+A1)
                        result['near']+=1
                    else:
                        t,tau1,H,J1,F=3/B,0,HF,J,0
                        result['far']+=1
                    assert r+t*x*(B**2-v**2)>=2*B*x+H*Y-J1-D('1e-60')
                    assert tau1*d*(1-r)+2*B*tau1*Y>=-F-D('1e-60')
        return floors,result
print(sys.version.split()[0],'finite checks, precision 320 and 390 decimal digits')
out=Counter()
for a,b in ((3,4),(4,3),(1,2),(1,10000),(999,1000),(47,53)):
    for z in (D(1),D(3),D('0.0078125')):
        lo=probe(a,b,z,320)
        hi=probe(a,b,z,390)
        assert lo[0]==hi[0]
        out.update(hi[1])
assert min(out.values())>0
print('PASS 18 parameter choices, m=2^p for p=24,60,120,240,480')
print('PASS identical floors at two precisions, centered limits tested for p>=240')
print('PASS bounded-jump and acceptance diagnostics',dict(out))
