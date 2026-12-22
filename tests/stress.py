"""Private finite diagnostics. Run from the Physical root with python3 -I -B tests/stress.py."""
import os
import sys
import traceback
from contextlib import redirect_stdout
from decimal import Decimal as R, getcontext
from fractions import Fraction as F
from math import isqrt
from pathlib import Path

getcontext().prec = 104
u, N = R(2).ln(), 240
prob = [R(2)**(-j-1) for j in range(N)]


def check(ok, *why):
    if not ok:
        raise AssertionError(why)


def dec(x):
    return R(x.numerator) / x.denominator


def circle(a, b, price):
    P, d = a+b, abs(a-b)
    xi = 2*price*P/d
    c = (4+(xi/price)**2)/(2*xi*P)
    D = 2*c/(xi*P)
    check(0 < D/c**2 == F(d*d, P*P+d*d) < F(1, 2), a, b, c, D)
    if (a, b, price) == (3, 4, 1):
        check((c, D) == (F(50, 49), F(50, 2401)), c, D)
    xi, zeta, c, D = map(dec, (xi, price, c, D))
    A = ((38*u-11)*c-13*u*D/c)/3
    check(A > 0 and 2*c*c*(1-1/(2*u)) > D, a, b, A)

    def arc(z):
        y = d+z/zeta
        g = (P*P+d*d-y*y).sqrt()
        return xi*(P-g), xi*y/(zeta*g), xi*(P*P+d*d)/(zeta*zeta*g**3)

    Z = zeta*(P-d)
    for j in (1, 7, 31, 63, 64):
        z = Z*j/64
        check(arc(z)[0] >= 2*z+c*z*z+D*z**3, a, b, j)
    z = min(Z, 1/c)*R('1e-19')
    check(abs((arc(z)[0]-2*z-c*z*z)/(D*z**3)-1) < R('1e-5'), a, b)
    return arc, Z, c, D, A


def partition(arc, Z, c, A, scale):
    # Minimize the raw sum over N consecutive cells. Endpoints 0 and N log 2
    # in q-scaled units are fixed. Newton uses only the circle and its derivatives.
    q = c*scale
    x = [j*u for j in range(N+1)]
    check(x[-1] < q*Z, q, Z)

    def weight(nodes):
        return sum((right-q*arc(left/q)[0]).exp() for left, right in zip(nodes, nodes[1:]))

    flat = weight(x)
    for _ in range(14):
        w, slope, bend = [], [], []
        for left, right in zip(x, x[1:]):
            h, hp, hpp = arc(left/q)
            w.append((right-q*h).exp())
            slope.append(hp)
            bend.append(hpp/q)
        # Solve the symmetric tridiagonal Hessian system for -gradient.
        diag, rhs = [None], [None]
        for j in range(1, N):
            v = w[j-1]+(slope[j]**2-bend[j])*w[j]
            r = slope[j]*w[j]-w[j-1]
            if j > 1:
                off = slope[j-1]*w[j-1]
                v -= off*off/diag[-1]
                r += off*rhs[-1]/diag[-1]
            check(v > 0, 'nonpositive pivot', j)
            diag.append(v)
            rhs.append(r)
        residual = max(abs(w[j-1]/w[j]-slope[j]) for j in range(1, N))
        if residual < R('1e-55'):
            break
        step = R(0)
        for j in range(N-1, 0, -1):
            step = (rhs[j]+slope[j]*w[j]*step)/diag[j]
            x[j] += step
        check(all(a < b for a, b in zip(x, x[1:])), 'unordered partition')
    else:
        raise ArithmeticError('Newton stagnation')
    total = sum(w)
    check(total < flat, 'flat partition no worse')
    # Complete the tail with widths u/q. Since h >= 2s, omitted total <= 4*2^-N.
    check(4*R(2)**(-N)*scale**2/total < R('1e-34'), 'tail')
    est = scale**2*((total/4).ln()+3*u*u/scale)/(3*u*u)
    shape = -(x[2]-2*x[1])*scale/(2*u*u)
    shift = max(abs(scale*(x[j+1]-x[j]-u) - ((1-2*u)*j*u+2*u-3*u*u)) for j in range(8))
    x[3] += 1/scale
    gap = scale**2*(weight(x)/total).ln()
    err = max(shift, abs(est-A/c), abs(shape-(1-1/(2*u))), abs(gap-R(3)/16))
    check(err < R(2000)/scale, q, est, shape, gap, err)
    print(f'  q={q:.5E} A/c fit={est:.14f} bend/c={shape:.12f} gap={gap:.12f} '
          f'width_err={shift:.2E} max_err={err:.2E} tol={R(2000)/scale:.1E} grad={residual:.1E}')
    return err

def shell(c, D, A):
    # Sum the geometric law directly, without tabulated moments.
    b, opt = (3*c).sqrt(), c*(1-1/(2*u))
    sigma = u/b
    errors = []
    for a in (R(0), opt-c/8, opt, opt+c/8):
        scores = [c*j*j+a*((j+1)**2-2*j*j) for j in range(N)]
        H = sum(p*(j-1)*(v-b*b) for j, (p, v) in enumerate(zip(prob, scores)))
        tau = sigma*H/2-b
        alpha, beta = tau-2*sigma*a, sigma*(c-a)
        U = [tau*(j-1)+sigma*(b*b-v) for j, v in enumerate(scores)]
        variance = sum(p*y*y for p, y in zip(prob, U))/2
        errors.append(abs(variance-(alpha**2-10*alpha*beta+33*beta**2))/c)
        if a == opt:
            errors.extend([abs(alpha+beta)/b, abs((2*b*tau+variance)/c-(4*u+R(2)/3))])
        for k in (-32*c*c, R(0), 32*c*c):
            third = sum(p*(k*((j+1)**3-2*j**3)+(2*a*c-D)*j**3) for j, p in enumerate(prob))
            price = u*third/(b*b)+2*b*tau+variance
            errors.append(abs((price-A)/c-8*u*u*((a-opt)/c)**2/3))
    check(max(errors) < R('1e-58'), c, max(errors))
    return max(errors)


def budgets():
    check(max(0, 6-int(4*(3*R(3).ln()).sqrt())) == 0, 'small m saturation')
    for rho in (R(1)/8, R(1), R(4)):
        target = 2*(rho*u)**2
        ratios = []
        for n in (8, 14, 17, 32, 128, 384):
            m = 1 << n
            logm = R(m).ln()
            raw = rho*(m*logm).sqrt()
            cut = int(raw)
            check(cut == isqrt(int(rho*rho*m*logm)) <= 2*m, rho, n)
            e = 2*m-cut
            logL = R(1 << e).ln() if n <= 17 else e*u
            s = m*R(4).ln()+logm/2-logL
            check(abs(s-(cut*u+logm/2))/s < R('1e-40'), rho, n)
            check(0 <= raw-cut < 1 and s > 1, rho, n)
            ratios.append(s*s/(m*s.ln())/target)
        check(abs(ratios[-1]-1) < R('0.04'), rho, ratios)
        print(f'  rho={rho} normalized ratio m=2^(8,14,17,32,128,384)',
              ' '.join(f'{v:.6f}' for v in ratios))


def run():
    print(f'Python {sys.version.split()[0]} / Decimal precision {getcontext().prec} / N={N}')
    print('Finite diagnostics only. No Lean replay, interval certification, global optimality,')
    print('cover enumeration, tensor simulation, limit proof or numerical inversion of E.')
    arcs = [circle(a, b, z) for a, b in [(1, k) for k in range(2, 67)] +
            [(3, 4), (47, 53), (1, 10**6), (10**6, 10**6+1)] for z in (F(1, 29), F(1), F(19))]
    print(f'Physical arcs={len(arcs)}. Exact rational D/c^2, Decimal positivity of A and 2ac-D.')
    print('Cubic lower bound at 5 points each. Relative small-z cubic tolerance 1e-5.')
    print('Shell drift, direct half-variance, cubic cancellation and quadratic bend gap.')
    print('4 bends x 3 formal cubic variations per arc, normalized error <1e-58.')
    print(f'  worst={max(shell(*a[2:]) for a in arcs):.3E}')
    print('Raw circle weights. Fixed finite endpoints, positive Newton pivots, relative gradient <1e-55.')
    print('Scaled log tail bound <1e-34. Move node 3 by 1/(q/c) in scaled coordinates.')
    print(f'Expected bend/c={1-1/(2*u):.12f}, scaled log gap=0.1875. Width shifts at j=0,...,7.')
    print('Max absolute error over A/c, bend/c, gap and shifts < 2000/(q/c).')
    print('Require >1000-fold error reduction at each q/c step (1e5, 1e9, 1e13, 1e18).')
    for a, b in [(3, 4), (1, 31), (47, 53)]:
        arc, Z, c, D, A = circle(a, b, F(1))
        if (a, b) == (3, 4):
            check(abs(A-(1887*u-550)/147) < R('1e-100'), A)
        print(f'  demands=({a},{b}) target A/c={A/c:.14f} A={A:.14f}')
        errors = [partition(arc, Z, c, A, R(10)**n) for n in (5, 9, 13, 18)]
        check(all(y < x/1000 for x, y in zip(errors, errors[1:])), errors)
    print('Dyadic budget floor, saturation control, loss identity (relative tolerance 1e-40).')
    print('Exact integer budgets through m=2^17, exponents thereafter. s^2/(m log s) divided')
    print('by 2(rho log 2)^2, tolerance 0.04 at the largest dimension only.')
    budgets()


if __name__ == '__main__':
    run()
