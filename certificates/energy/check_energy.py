#!/usr/bin/env python3
"""Independent checker of the energy covers in Computation 2.1.

Section 9 derives the power series at the axis, the first derivatives
in the box variable, the tail bound and the centred test at the wall.
The evaluation uses mpmath interval arithmetic (iv, 128 bits).

Usage:
  check_energy.py jbound
  check_energy.py cert  --n N --boxes FILE [--log FILE] --Re R --lam0 L --a0 A --a1 B --at P [--drop K]
  check_energy.py claim --n N --Re R --lam0 L --a0 A --a1 B --at P
  check_energy.py piece --n N --boxes-dir DIR
Exit status 0 iff the claim is re-established.
"""
import argparse, json, resource, sys, time
from fractions import Fraction as Fr
from mpmath import iv

from mpmath import mp
def finite(x):
    if not all(mp.isfinite(mp.make_mpf(e)) for e in x._mpi_):
        raise ArithmeticError("non-finite interval endpoint")
    return x

iv.prec = 128
ZERO = iv.mpf(0)
ONE = iv.mpf(1)

# ----------------------------------------------------------------------------------------- numbers

def q(x):
    """Exact rational from a certificate token; a decimal float token is taken as the binary double it denotes."""
    x = x.strip()
    if any(ch in x for ch in '.eE') and '/' not in x:
        return Fr(float(x))
    return Fr(x)

def ivq(x):
    x = Fr(x)
    return iv.mpf(x.numerator) / iv.mpf(x.denominator)

def ivhull(lo, hi):
    return iv.mpf([ivq(lo).a, ivq(hi).b])

def up(x):          # upper endpoint of a real interval, as an interval point
    return finite(x).b

def excl0(x):       # real interval certainly excludes 0
    return finite(x).a > 0 or x.b < 0

# ------------------------------------------------------------------------------------------- jets
# A jet is (vr, vi, dr, di): value and derivative in the box variable, real and imaginary parts,
# each an mpmath real interval enclosing the set of values over the box.

def jadd(x, y): return (x[0]+y[0], x[1]+y[1], x[2]+y[2], x[3]+y[3])
def jsub(x, y): return (x[0]-y[0], x[1]-y[1], x[2]-y[2], x[3]-y[3])
def jneg(x): return (-x[0], -x[1], -x[2], -x[3])
def jsc(c, x): return (c*x[0], c*x[1], c*x[2], c*x[3])          # c a real constant interval
def jmi(x): return (-x[1], x[0], -x[3], x[2])                     # multiply by i
def jrm(p, x):                                                     # p = (pv, pd) a real jet
    pv, pd = p
    return (pv*x[0], pv*x[1], pd*x[0] + pv*x[2], pd*x[1] + pv*x[3])
def jmul(x, y):
    vr = x[0]*y[0] - x[1]*y[1]
    vi = x[0]*y[1] + x[1]*y[0]
    dr = x[2]*y[0] - x[3]*y[1] + x[0]*y[2] - x[1]*y[3]
    di = x[2]*y[1] + x[3]*y[0] + x[0]*y[3] + x[1]*y[2]
    return (vr, vi, dr, di)
def jnorm(x):       # upper bound of N(x) = |x| + |x'|  (|z| <= |Re z| + |Im z|)
    for t in x: finite(t)
    return up(abs(x[0]) + abs(x[1]) + abs(x[2]) + abs(x[3]))
JZ = (ZERO, ZERO, ZERO, ZERO)
J1 = (ONE, ZERO, ZERO, ZERO)

# ------------------------------------------------------------------------- the series and D_E

_consts = {}
def consts(n, Re, k):
    key = (n, Re, k)
    if key not in _consts:
        _consts[key] = (
            ivq(Fr(Re) / (4 * k * (k + n))),                     # 1/(4 nu k (k+n))
            ivq(Fr(4 * (k + n)) / Re),                           # 4 nu (k+n)
            ivq(Fr(Re) / (8 * k * (k + n) * (k + n + 1))),       # 1/(8 nu k (k+n)(k+n+1))
            ivq(Fr(1, 4 * k * (k + n))),                         # 1/(4 k (k+n))
            ivq(Fr(n + k + 1, k + 1)),
            ivq(Fr(1, k + 1)),
            iv.mpf(k + n), iv.mpf(k))
    return _consts[key]

def theta(n, Re, k, S, Al):
    """Upper bound for the one-step ratio at every k' >= k with weight mu = 1."""
    Ri = ivq(Re)
    gc = (Al + 1 + S) * Ri / (4 * k * (k + n))
    r2 = S + 1 + Al * (Al + 1 + S) / k
    ga = (S + 1) * Ri / (8 * k * (k + n + 1)) + r2 * Ri / (8 * (k + n) * (k + n + 1))
    gp = (S + 1) / (4 * k) + r2 / (4 * (k + n))
    gb = ((n + k + 1) * ga + Al * gc) / (k + 1)
    return max(up(gc), up(ga), up(gp), up(gb))

KMAX = 900
STAT = {'evals': 0, 'Kmax_used': 0}

def boundary_values(n, Re, s, al, init):
    """One regular solution, (phi+(1), phi-(1), w(1)) as jets with the tail enclosed.
    s = (sv, sd), al = (av, ad): real jets of sigma_E = lam + nu alpha^2 and alpha.
    init: n >= 1: (a0, b0, c0); n = 0: (a0, c0, d0)  (b0 = 0)."""
    nu = ivq(Fr(1) / Re)
    S = up(abs(s[0])) + up(abs(s[1]))
    Al = up(abs(al[0])) + up(abs(al[1]))
    ia = lambda x: jmi(jrm(al, x))                       # i alpha x
    if n >= 1:
        a0, b0, c0 = init
        d0 = jsub(jsc(-2 * nu, jadd(jsc(iv.mpf(n + 1), a0), ia(c0))), jsc(ivq(Fr(1, 2 * n)), jrm(s, b0)))
    else:
        a0, c0, d0 = init
        b0 = JZ
    b1 = jneg(jadd(jsc(iv.mpf(n + 1), a0), ia(c0)))
    a = [a0]; b = [b0, b1]; c = [c0]; d = [d0]
    Sa, Sb, Sc = a0, jadd(b0, b1), c0
    Y = [max(jnorm(a0), jnorm(b1), jnorm(c0), jnorm(d0))]
    Ymax = Y[0]
    small = Ymax * iv.mpf(2) ** (-(iv.prec + 16))
    k = 0
    while True:
        k += 1
        if k > KMAX:
            raise RuntimeError('series did not reach the tail regime by K = %d' % KMAX)
        inv4, fnu, inv8, inv4p, rb, rk1, kn, kk = consts(n, Re, k)
        am2 = a[k - 2] if k >= 2 else JZ
        ck = jsc(inv4, jadd(jsub(ia(d[k - 1]), jsc(iv.mpf(0.5), jadd(am2, b[k - 1]))), jrm(s, c[k - 1])))
        R1 = jsub(jrm(s, a[k - 1]), c[k - 1])
        R2 = jadd(jsub(jrm(s, b[k]), c[k - 1]), jsc(fnu, ia(ck)))
        ak = jsc(inv8, jsub(jsc(kn, R1), jsc(kk, R2)))
        dk = jneg(jsc(inv4p, jadd(jsc(kn, R1), jsc(kk, R2))))
        bk1 = jneg(jadd(jsc(rb, ak), jsc(rk1, ia(ck))))
        a.append(ak); c.append(ck); d.append(dk); b.append(bk1)
        Sa = jadd(Sa, ak); Sb = jadd(Sb, bk1); Sc = jadd(Sc, ck)
        yk = max(jnorm(ak), jnorm(bk1), jnorm(ck), jnorm(dk))
        Y.append(yk)
        if yk > Ymax:
            Ymax = yk; small = Ymax * iv.mpf(2) ** (-(iv.prec + 16))
        if k >= 4 and max(Y[k], Y[k - 1]) <= finite(small):
            th = theta(n, Re, k + 1, S, Al)
            if th <= 0.25:
                Q = max(Y[k], Y[k - 1])
                T = 2 * th * Q / (1 - th)
                Tb = iv.mpf([-finite(T).b, T.b])
                tail = (Tb, Tb, Tb, Tb)
                STAT['Kmax_used'] = max(STAT['Kmax_used'], k)
                return jadd(Sa, tail), jadd(Sb, tail), jadd(Sc, tail)

def det3(M):
    (a, b, c), (d, e, f), (g, h, i) = M
    return jadd(jsub(jmul(a, jsub(jmul(e, i), jmul(f, h))), jmul(b, jsub(jmul(d, i), jmul(f, g)))),
                jmul(c, jsub(jmul(d, h), jmul(e, g))))

def DE(n, Re, lam, alpha, var):
    """Jet of D_E over the box: lam, alpha real intervals; var in ('lam', 'alpha') is the jet variable."""
    STAT['evals'] += 1
    nu = ivq(Fr(1) / Re)
    if var == 'lam':
        s = (lam + nu * alpha * alpha, ONE); al = (alpha, ZERO)
    else:
        s = (lam + nu * alpha * alpha, 2 * nu * alpha); al = (alpha, ONE)
    inits = [(J1, JZ, JZ), (JZ, J1, JZ), (JZ, JZ, J1)]
    cols = [boundary_values(n, Re, s, al, ini) for ini in inits]
    M = [[cols[j][i] for j in range(3)] for i in range(3)]     # rows phi+, phi-, w; columns: solutions
    return det3(M)

def box_ok(n, Re, kind, fixed, lo, hi):
    """kind 'point': alpha = fixed, lam in [lo, hi]; kind 'line': lam = fixed, alpha in [lo, hi].
    True iff D_E certainly has no zero on the box."""
    var = 'lam' if kind == 'point' else 'alpha'
    m = (lo + hi) / 2
    h = ivq((hi - lo) / 2)
    fx = ivq(fixed)
    if kind == 'point':
        Dm = DE(n, Re, ivq(m), fx, var); Db = DE(n, Re, ivhull(lo, hi), fx, var)
    else:
        Dm = DE(n, Re, fx, ivq(m), var); Db = DE(n, Re, fx, ivhull(lo, hi), var)
    H = iv.mpf([-h.b, h.b])
    re = Dm[0] + H * Db[2]
    im = Dm[1] + H * Db[3]
    for u in (*Dm, *Db, re, im): finite(u)
    return excl0(re) or excl0(im) or excl0(Db[0]) or excl0(Db[1])

def establish(n, Re, kind, fixed, lo, hi, maxdepth, fails, log):
    """Re-establish 'no zero on [lo, hi]' by bisection; returns number of accepted sub-boxes."""
    stack = [(lo, hi, 0)]
    acc = 0
    while stack:
        a, b, dep = stack.pop()
        if box_ok(n, Re, kind, fixed, a, b):
            acc += 1
            continue
        if dep >= maxdepth:
            fails.append((kind, str(fixed), str(a), str(b)))
            log('FAIL %s fixed=%s [%s, %s] = [%.10g, %.10g]' % (kind, fixed, a, b, float(a), float(b)))
            continue
        m = (a + b) / 2
        stack.append((m, b, dep + 1)); stack.append((a, m, dep + 1))
    return acc

# --------------------------------------------------------------------------------- coverage, exact

def covers(intervals, lo, hi):
    """Exact: is [lo, hi] contained in the union of the closed intervals? Returns (ok, first uncovered point)."""
    iv_ = sorted(intervals)
    x = lo
    for a, b in iv_:
        if a > x:
            break
        if b > x:
            x = b
        if x >= hi:
            return True, None
    return (x >= hi), (None if x >= hi else x)

# ------------------------------------------------------------------------------- j01 > 2.40417

def j01_bound():
    """Exact rational proof that J0 > 0 on [0, x*] with x* = 240417/100000, so j01 > x* and j01^2 > 5.78.
    (i) J1(x) > 0 on (0, 5/2]: J1(x)/(x/2) = sum (-1)^m t_m, t_m = (x/2)^{2m}/(m!(m+1)!), t_{m+1}/t_m =
        (x/2)^2/((m+1)(m+2)) <= (25/16)/2 < 1, so the alternating series is >= t_0 - t_1 = 1 - (x/2)^2/2 >= 7/32 > 0.
        Hence J0' = -J1 < 0 on (0, x*], J0 decreasing there.
    (ii) J0(x*) > 0: J0(x) = sum (-1)^m u_m, u_m = (x/2)^{2m}/(m!)^2; u_{m+1}/u_m = (x/2)^2/(m+1)^2 < 1 for m >= 1,
        so sum_{m >= 2M+2} (-1)^m u_m >= 0 and J0(x*) >= sum_{m=0}^{2M+1} (-1)^m u_m, computed exactly."""
    x = Fr(240417, 100000)
    y = (x / 2) ** 2
    assert y / 2 < 1 and 1 - Fr(25, 16) / 2 > 0 and x <= Fr(5, 2)
    assert all(y / ((m + 1) ** 2) < 1 for m in range(1, 50))
    from math import factorial
    lower = sum((-1) ** m * y ** m / Fr(factorial(m)) ** 2 for m in range(0, 2 * 6 + 2))
    ok = lower > 0 and x * x > Fr(578, 100)
    return ok, lower, x * x

# ------------------------------------------------------------------------------------- drivers

def read_boxes(path):
    pts, lines = [], []
    for ln in open(path):
        t = ln.split()
        if not t:
            continue
        if t[0] == 'point':
            pts.append((q(t[1]), q(t[2]), q(t[3])))
        elif t[0] == 'line':
            lines.append((q(t[1]), q(t[2]), q(t[3])))
        else:
            raise ValueError('bad line: ' + ln)
    return pts, lines

def read_logjson(path):
    last = [l for l in open(path) if l.strip().startswith('{')][-1]
    return json.loads(last)

def Lam_of(Re):
    return 1 - Fr(578, 100) / Fr(Re)

def run_cert(n, Re, lam0, a0, a1, at, boxes, logpath, drop, out):
    t0 = time.time()
    res = {'mode': 'cert', 'n': n, 'Re': str(Re), 'lam0': str(lam0), 'a0': str(a0), 'a1': str(a1),
           'at': str(at), 'boxes': boxes}
    Lam = Lam_of(Re)
    problems = []
    pts, lines = read_boxes(boxes)
    if drop is not None:
        allb = [('p', x) for x in pts] + [('l', x) for x in lines]
        kind, x = allb.pop(drop)
        out('doctored: removed box %d: %s %s' % (drop, kind, [str(v) for v in x]))
        pts = [x for k, x in allb if k == 'p']; lines = [x for k, x in allb if k == 'l']
        res['dropped'] = drop
    if logpath:
        J = read_logjson(logpath)
        for key, val in (('n', n), ('Re', Re), ('lam0', lam0), ('a0', a0), ('a1', a1), ('at', at), ('Lam', Lam)):
            if Fr(str(J[key])) != Fr(val):
                problems.append('log parameter %s = %s differs from the claim %s' % (key, J[key], val))
    # parameter facts
    if not (lam0 < Lam):
        problems.append('lam0 >= Lam')
    if not (a0 <= at <= a1):
        problems.append('alpha_p not in [a0, a1]')
    if n == 0 and not (a0 > 0):
        problems.append('n = 0 needs a0 > 0')
    for (ap, c, r) in pts:
        if ap != at:
            problems.append('point at alpha %s != alpha_p %s' % (ap, at))
        if r < 0:
            problems.append('negative radius')
    for (l0, lo, hi) in lines:
        if l0 != lam0:
            problems.append('line at lambda %s != lam0 %s' % (l0, lam0))
        if lo > hi:
            problems.append('line box with lo > hi')
    okp, gapp = covers([(c - r, c + r) for (_, c, r) in pts], lam0, Lam)
    okl, gapl = covers([(lo, hi) for (_, lo, hi) in lines], a0, a1)
    if not okp:
        problems.append('point intervals do not cover [lam0, Lam]: first uncovered at %s (%.10g)' % (gapp, float(gapp)))
    if not okl:
        problems.append('line boxes do not cover [a0, a1]: first uncovered at %s (%.10g)' % (gapl, float(gapl)))
    res['coverage_point'] = okp; res['coverage_line'] = okl
    out('coverage: point %s, line %s; %d point intervals, %d line boxes' % (okp, okl, len(pts), len(lines)))
    # analytic re-establishment, box by box (only the parts inside the claim matter, but every box is checked)
    fails = []
    nacc = 0
    for (ap, c, r) in pts:
        lo, hi = c - r, c + r
        t1 = time.time()
        k = establish(n, Re, 'point', ap, lo, hi, 14, fails, out)
        nacc += k
        out('point alpha=%s [%.8g, %.8g]: %d sub-boxes, %.1fs' % (ap, float(lo), float(hi), k, time.time() - t1))
    for (l0, lo, hi) in lines:
        t1 = time.time()
        k = establish(n, Re, 'line', l0, lo, hi, 14, fails, out)
        nacc += k
        out('line lam=%s [%.8g, %.8g]: %d sub-boxes, %.1fs' % (l0, float(lo), float(hi), k, time.time() - t1))
    if fails:
        problems.append('%d boxes could not be re-established' % len(fails))
    res.update({'accepted_subboxes': nacc, 'fails': fails, 'problems': problems, 'ok': not problems,
                'evals': STAT['evals'], 'K_max_used': STAT['Kmax_used'], 'time_s': round(time.time() - t0, 1),
                'maxrss_MB': resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024})
    return res

def run_claim(n, Re, lam0, a0, a1, at, out, pieces_l=16, pieces_p=16, maxdepth=24):
    """Own partition: re-establish the claim from scratch (for controls)."""
    t0 = time.time()
    Lam = Lam_of(Re)
    fails = []
    for j in range(pieces_p):
        lo = lam0 + (Lam - lam0) * j / pieces_p; hi = lam0 + (Lam - lam0) * (j + 1) / pieces_p
        establish(n, Re, 'point', at, lo, hi, maxdepth, fails, out)
        if fails:
            break
    if not fails:
        for j in range(pieces_l):
            lo = a0 + (a1 - a0) * j / pieces_l; hi = a0 + (a1 - a0) * (j + 1) / pieces_l
            establish(n, Re, 'line', lam0, lo, hi, maxdepth, fails, out)
    res = {'mode': 'claim', 'n': n, 'Re': str(Re), 'lam0': str(lam0), 'a0': str(a0), 'a1': str(a1), 'at': str(at),
           'fails': [(k, f, a, b, float(Fr(a)), float(Fr(b))) for (k, f, a, b) in fails], 'ok': not fails,
           'evals': STAT['evals'], 'time_s': round(time.time() - t0, 1),
           'maxrss_MB': resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024}
    return res

# The parameters are fixed by the statement, independently of the covers.
A1 = {0: Fr(874, 100), 1: Fr(874, 100), 2: Fr(874, 100), 3: Fr(874, 100), 4: Fr(856, 100), 5: Fr(813, 100),
      6: Fr(756, 100), 7: Fr(679, 100), 8: Fr(575, 100), 9: Fr(425, 100), 10: Fr(1)}

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('mode', choices=['jbound', 'cert', 'claim', 'piece'])
    ap.add_argument('--n', type=int); ap.add_argument('--boxes'); ap.add_argument('--log')
    ap.add_argument('--boxes-dir'); ap.add_argument('--Re'); ap.add_argument('--lam0')
    ap.add_argument('--a0'); ap.add_argument('--a1'); ap.add_argument('--at'); ap.add_argument('--drop', type=int)
    A = ap.parse_args()
    out = lambda s: print(s, flush=True)
    ok, lower, x2 = j01_bound()
    out('j01 > 240417/100000: %s (J0 lower bound %.6g at x*, x*^2 = %.8f > 5.78)' % (ok, float(lower), float(x2)))
    if A.mode == 'jbound':
        sys.exit(0 if ok else 1)
    if A.mode == 'piece':
        n = A.n; Re = Fr(81); lam0 = Fr(-1, 2000); a0 = Fr(1, 10) if n == 0 else Fr(0); a1 = A1[n]; at = a0
        boxes = '%s/n%d.boxes' % (A.boxes_dir, n); logp = '%s/n%d.log' % (A.boxes_dir, n)
        res = run_cert(n, Re, lam0, a0, a1, at, boxes, logp, A.drop, out)
    elif A.mode == 'cert':
        res = run_cert(A.n, Fr(A.Re), Fr(A.lam0), Fr(A.a0), Fr(A.a1), Fr(A.at), A.boxes, A.log, A.drop, out)
    else:
        res = run_claim(A.n, Fr(A.Re), Fr(A.lam0), Fr(A.a0), Fr(A.a1), Fr(A.at), out)
    res['j01_bound'] = ok
    if not ok:
        res['ok'] = False
    print(json.dumps(res), flush=True)
    sys.exit(0 if res['ok'] else 1)

if __name__ == '__main__':
    main()
