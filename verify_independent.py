"""Independent R1 referee verification (does NOT import verify_primary.py).

Everything is derived from the primitive model
    Y = (theta * x_C^rho + eps * x_L^rho)^(1/rho),  x_C = A_C C / theta,  x_L = A_L L / eps,
    rho = 1 - 1/sigma,  q = 1/sigma,
and factor prices are computed as *derivatives of Y* (symbolically and by finite
differences), never from the paper's closed forms.  Each closed form claimed in
manuscript.tex is then compared against those primitives.
"""
import random
import sympy as sp
from mpmath import mp, mpf, log as mlog, exp as mexp, diff as mdiff

mp.dps = 120
random.seed(20261217)
PASS = 0
FAIL = []


def ok(cond, name):
    global PASS
    if cond:
        PASS += 1
    else:
        FAIL.append(name)
        print("FAIL:", name)


def zero(expr, name, draws=12):
    """Exact symbolic expression (derivatives taken by SymPy) evaluated at random
    high-precision points; sigma avoids 1, theta in (0,1), everything else positive."""
    syms = sorted(expr.free_symbols, key=str)
    good = True
    for _ in range(draws):
        sub = {}
        for s_ in syms:
            nm = str(s_)
            if nm == "theta":
                sub[s_] = sp.Rational(random.randint(5, 95), 100)
            elif nm == "sigma":
                sub[s_] = sp.Rational(random.choice([1, 2, 3, 5, 7, 9, 11, 13, 15, 30]), random.choice([4, 6, 8]))
                if sub[s_] == 1:
                    sub[s_] = sp.Rational(5, 4)
            else:
                sub[s_] = sp.Rational(random.randint(11, 400), 37)
        val = sp.N(expr.subs(sub), 80)
        good &= abs(complex(val)) < 1e-45
    ok(good, name)


def close(u, v, name, rel=mpf("1e-40")):
    u, v = mpf(u), mpf(v)
    ok(abs(u - v) <= rel * max(abs(u), abs(v), mpf(1)), name + f" [{u} vs {v}]")


section = lambda s: print("\n==== " + s + " ====")

# ---------------------------------------------------------------- 1. symbolic
section("1. Symbolic CES identities from primitives (Theorem 1, eq. (1))")
C, L, AC, AL, th, sg = sp.symbols("C L A_C A_L theta sigma", positive=True)
rho = 1 - 1 / sg
q = 1 / sg
ep = 1 - th
X, H = AC * C, AL * L
D = th * (X / th) ** rho + ep * (H / ep) ** rho
Y = D ** (1 / rho)
a = th ** q * AC ** rho
B = H ** rho
b = ep ** q * B
zero(D - (a * C ** rho + b), "reduced form theta x_C^rho + eps x_L^rho = a C^rho + b")
wL = sp.diff(Y, L)
RC = sp.diff(Y, C)
zero(wL / (AL * (ep * Y / H) ** q) - 1, "w = A_L (eps Y/H)^q")
zero(RC / (AC * (th * Y / X) ** q) - 1, "R = A_C (theta Y/X)^q")
zero(wL * L / Y - b / (a * C ** rho + b), "s_L = b/(aC^rho+b)")
zero(wL - (b / L) * Y ** (1 - rho), "w = (b/L) Y^(1-rho)")
zero(RC - a * C ** (rho - 1) * Y ** (1 - rho), "R = a C^(rho-1) Y^(1-rho)")
zero(wL * L + RC * C - Y, "Euler exhaustion wL + RC = Y")
lam = sp.symbols("lambda", positive=True)
zero(Y.subs({C: lam * C, L: lam * L}, simultaneous=True) - lam * Y, "constant returns")
zero((-rho / (1 - rho)) - (1 - sg), "-rho/(1-rho) = 1 - sigma (Lean eta exponent)")
zero(q * (1 - sg) + rho, "q(1-sigma) = -rho")
zero(q / rho - 1 / (sg - 1), "q/rho = 1/(sigma-1)")
# eq (1): u = B eta^q with eta = eps C^(1-sigma)
eta = ep * C ** (1 - sg)
zeta = ep * C
u = B * eta ** q
zero(u - b / C ** rho, "u = b/C^rho")
zero(b / (a * C ** rho + b) - u / (a + u), "s_L = u/(a+u)")
zero((Y / C) ** rho - (a + u), "V^rho = a+u")
zero(wL - (B / L) * (zeta * Y / C) ** q, "w = (B/L)(zeta V)^q")
zero((B / L) - AL / H ** q, "B/L = A_L/H^q")
# Theorem 2 constants
zero(b ** (1 / rho) - ep ** (-1 / (1 - sg)) * H, "Y_max = b^(1/rho) = eps^(-1/(1-sigma)) H")
zero((b ** (1 / rho)).subs(sg, sp.Rational(1, 2)) - H / ep ** 2, "sigma=1/2 ceiling H/eps^2")
zero(b * (b ** (1 / rho)) ** (1 - rho) - b ** (1 / rho), "w limit b/L Y_max^(1-rho) = Y_max/L")
# Theorem 5 constant w*(m)
m = sp.symbols("m", positive=True)
zero((B / L) * (m * AC) ** q - AL * (AC * m / (AL * L)) ** (1 / sg), "w*(m) constant")
# share converse
sL = sp.symbols("s_L", positive=True)
aa, BB, ee = sp.symbols("a B eta", positive=True)
uu = BB * ee ** q
zero((aa * (uu / (aa + uu)) / (BB * (1 - uu / (aa + uu)))) ** sg - ee, "eta = [a s_L/(B(1-s_L))]^(1/q)")

section("2. Local wage impact (Theorem 6), symbolic")
r, t, Xs, Hs, z = sp.symbols("r t X H z", positive=True)  # r here a positive symbol; sign handled numerically below
rr = sp.symbols("rho", real=True, nonzero=True)
qq = 1 - rr
e2 = 1 - t
Dloc = t ** qq * Xs ** rr + e2 ** qq * Hs ** rr
logw = qq * sp.log(e2) + (qq / rr) * sp.log(Dloc)  # + log(B/L): independent of t
dlog = sp.diff(logw, t)
zz = (Xs / t) / (Hs / e2)
claimed = qq / (rr * e2) * ((e2 - rr) * zz ** rr - e2) / (t * zz ** rr + e2)
# numeric-symbolic check across both regimes
for rv in [sp.Rational(-3), sp.Rational(-1), sp.Rational(-1, 3), sp.Rational(1, 4), sp.Rational(1, 2), sp.Rational(3, 4)]:
    for tv in [sp.Rational(1, 10), sp.Rational(1, 2), sp.Rational(9, 10)]:
        for Xv, Hv in [(2, 3), (sp.Rational(7, 2), sp.Rational(1, 5)), (11, 13)]:
            sub = {rr: rv, t: tv, Xs: Xv, Hs: Hv}
            lhs = sp.N(dlog.subs(sub), 60)
            rhs = sp.N(claimed.subs(sub), 60)
            ok(abs(lhs - rhs) < 1e-50, f"dlogw/dtheta formula rho={rv} theta={tv} X={Xv} H={Hv}")
# z* annihilates the numerator
for rv in [-2, -0.5, 0.2, 0.3]:
    for ev in [0.4, 0.6, 0.9]:
        if ev > rv:
            evm, rvm = mpf(str(ev)), mpf(str(rv))
            zs = (evm / (evm - rvm)) ** (1 / rvm)
            close((evm - rvm) * zs ** rvm - evm, 0, f"z* zero of numerator rho={rv} eps={ev}", rel=mpf("1e-60"))
zero(((sp.Rational(1, 2)) / (sp.Rational(1, 2) + 1)) ** (-1) - 3, "sigma=1/2, theta=1/2 -> z*=3")

# ---------------------------------------------------------------- numeric model
M = mpf


def prim(Cv, Lv, ACv, ALv, ev, sigv):
    """Primitive output, wage and rental computed as numerical derivatives of Y.
    The residual labor mass eps is passed directly so that eps ~ 1e-500 is exact."""
    def Yf(Cx, Lx, e=ev):
        thx = 1 - e
        xC = ACv * Cx / thx
        xL = ALv * Lx / e
        if sigv == 1:
            return xC ** thx * xL ** e
        rv = 1 - 1 / mpf(sigv)
        return (thx * xC ** rv + e * xL ** rv) ** (1 / rv)
    # 2500 working digits: in collapse rows w/Y ~ 1e-600, so the finite difference
    # of Y needs far more than the default precision to avoid cancellation.
    with mp.workdps(2500):
        y = Yf(Cv, Lv)
        w = mdiff(lambda x: Yf(Cv, x), Lv)
        R = mdiff(lambda x: Yf(x, Lv), Cv)
    return +y, +w, +R, Yf


section("3. Finite-difference prices, Euler and monotonicity (Theorem 1)")
for sigv in [M("0.25"), M("0.5"), M("0.8"), M(1), M("1.5"), M(2), M(5)]:
    for _ in range(6):
        Cv, Lv = M(random.uniform(0.1, 50)), M(random.uniform(0.1, 5))
        ACv, ALv, thv = M(random.uniform(0.2, 3)), M(random.uniform(0.2, 3)), M(random.uniform(0.05, 0.95))
        y, w, R, Yf = prim(Cv, Lv, ACv, ALv, 1 - thv, sigv)
        close(w * Lv + R * Cv, y, f"Euler sigma={sigv}", rel=M("1e-30"))
        if sigv != 1:
            rv = 1 - 1 / sigv
            av = thv ** (1 / sigv) * ACv ** rv
            bv = (1 - thv) ** (1 / sigv) * (ALv * Lv) ** rv
            close(w * Lv / y, bv / (av * Cv ** rv + bv), f"share formula sigma={sigv}", rel=M("1e-30"))
        y2, w2, _, _ = prim(Cv * M("1.3"), Lv, ACv, ALv, 1 - thv, sigv)
        ok(y2 > y and w2 > w, f"Y and w strictly increase in C, sigma={sigv}")
        s1, s2 = w * Lv / y, w2 * Lv / y2
        if sigv > 1:
            ok(s2 < s1, f"share falls for rho>0 sigma={sigv}")
        elif sigv < 1:
            ok(s2 > s1, f"share rises for rho<0 sigma={sigv}")

section("4. Fixed automation asymptotics (Theorem 2)")
ACv, ALv, Lv, thv = M("1.7"), M("0.6"), M("2.0"), M("0.7")
for sigv in [M("1.5"), M(2), M(4)]:
    rv, qv = 1 - 1 / sigv, 1 / sigv
    av = thv ** qv * ACv ** rv
    bv = (1 - thv) ** qv * (ALv * Lv) ** rv
    Cv = M(10) ** 60
    y, w, _, _ = prim(Cv, Lv, ACv, ALv, 1 - thv, sigv)
    s = w * Lv / y
    close(Cv ** rv * s, bv / av, f"C^rho s_L -> b/a sigma={sigv}", rel=M("1e-12"))
    close(w / Cv ** qv, bv / Lv * (av ** (1 / rv)) ** qv, f"w/C^q -> (b/L)(a^(1/rho))^q sigma={sigv}", rel=M("1e-12"))
# sigma = 2 narrative: w ~ C^(1/2), s_L ~ C^(-1/2)
sigv = M(2)
y1, w1, _, _ = prim(M(10) ** 40, Lv, ACv, ALv, 1 - thv, sigv)
y2, w2, _, _ = prim(M(10) ** 42, Lv, ACv, ALv, 1 - thv, sigv)
close(mlog(w2 / w1) / mlog(100), M("0.5"), "sigma=2 wage elasticity 1/2", rel=M("1e-10"))
close(mlog((w2 * Lv / y2) / (w1 * Lv / y1)) / mlog(100), M("-0.5"), "sigma=2 share elasticity -1/2 (reciprocal of sqrt C, NOT of C)", rel=M("1e-10"))
for sigv in [M("0.25"), M("0.5"), M("0.8")]:
    rv, qv = 1 - 1 / sigv, 1 / sigv
    bv = (1 - thv) ** qv * (ALv * Lv) ** rv
    Ymax = bv ** (1 / rv)
    close(Ymax, (1 - thv) ** (-1 / (1 - sigv)) * ALv * Lv, f"Y_max closed form sigma={sigv}")
    for Cv in [M(1), M(10) ** 3, M(10) ** 9]:
        y, _, _, _ = prim(Cv, Lv, ACv, ALv, 1 - thv, sigv)
        ok(y < Ymax, f"strict ceiling sigma={sigv} C={Cv}")
    y, w, _, _ = prim(M(10) ** 80, Lv, ACv, ALv, 1 - thv, sigv)
    close(y, Ymax, f"Y -> Y_max sigma={sigv}", rel=M("1e-15"))
    close(w * Lv / y, 1, f"s_L -> 1 sigma={sigv}", rel=M("1e-15"))
    close(w, Ymax / Lv, f"w -> Y_max/L sigma={sigv}", rel=M("1e-15"))

section("5. Finite-stock bounds (Theorem 3), random interior allocations")
cnt = 0
for _ in range(400):
    sigv = M(random.choice(["0.2", "0.5", "0.7", "0.9", "1.2", "2", "3", "8"]))
    rv, qv = 1 - 1 / sigv, 1 / sigv
    Cv = M(10) ** random.uniform(-3, 12)
    ev = M(10) ** random.uniform(-9, -0.01)
    ACv, ALv, Lv = (M(random.uniform(0.1, 4)) for _ in range(3))
    thv = 1 - ev
    y, w, _, _ = prim(Cv, Lv, ACv, ALv, ev, sigv)
    av = thv ** qv * ACv ** rv
    Bv = (ALv * Lv) ** rv
    uv = Bv * (ev * Cv ** (1 - sigv)) ** qv
    Mv = max(av, uv)
    vlo, vhi = sorted([Mv ** (1 / rv), (2 * Mv) ** (1 / rv)])
    s, V, z_ = w * Lv / y, y / Cv, ev * Cv
    tol = M("1e-60")
    ok(uv / (2 * Mv) <= s * (1 + tol) and s <= uv / Mv * (1 + tol), "share bound")
    ok(vlo <= V * (1 + tol) and V <= vhi * (1 + tol), "V bound")
    ok(Bv / Lv * (z_ * vlo) ** qv <= w * (1 + tol) and w <= Bv / Lv * (z_ * vhi) ** qv * (1 + tol), "wage bound")
    cnt += 1
print("random allocations checked:", cnt)

section("6. Joint-limit phase diagram (Theorems 4-5 and power-path table)")


def pathvals(Cv, p, sigv, ACv=M("1.3"), ALv=M("0.7"), Lv=M("1.9")):
    ev = Cv ** (-p)
    y, w, _, _ = prim(Cv, Lv, ACv, ALv, ev, sigv)
    return w * Lv / y, w, y / Cv


for sigv in [M("0.25"), M("0.5"), M("0.75")]:
    rv, qv = 1 - 1 / sigv, 1 / sigv
    ACv, ALv, Lv = M("1.3"), M("0.7"), M("1.9")
    a0, Bv = ACv ** rv, (ALv * Lv) ** rv
    big, bigger = M(10) ** 200, M(10) ** 400
    # row p < 1 - sigma
    p = (1 - sigv) / 2
    s1, w1, V1 = pathvals(big, p, sigv); s2, w2, V2 = pathvals(bigger, p, sigv)
    # |s_L - 1| ~ 1e-300 here, below working precision, so use <= on the gap
    ok(abs(s2 - 1) <= abs(s1 - 1) < M("1e-5") and w2 > w1 > M(10) ** 10 and V2 < V1 < M("1e-5"), f"row p<1-sigma sigma={sigv}")
    # row p = 1 - sigma
    s1, w1, V1 = pathvals(bigger, 1 - sigv, sigv)
    close(s1, Bv / (a0 + Bv), f"row p=1-sigma share sigma={sigv}", rel=M("1e-30"))
    close(V1, (a0 + Bv) ** (1 / rv), f"row p=1-sigma V sigma={sigv}", rel=M("1e-30"))
    ok(w1 > M(10) ** 50, f"row p=1-sigma wage diverges sigma={sigv}")
    # corridor 1-sigma < p < 1 (midpoint 1 - sigma/2)
    p = 1 - sigv / 2
    s1, w1, V1 = pathvals(big, p, sigv); s2, w2, V2 = pathvals(bigger, p, sigv)
    ok(s2 < s1 < M("1e-5") and w2 > w1 > M(10) ** 10, f"corridor midpoint sigma={sigv}")
    close(V2, ACv, f"corridor V -> A_C sigma={sigv}", rel=M("1e-20"))
    # widths
    close((1) - (1 - sigv), sigv, f"corridor width sigma={sigv}")
for sigv in [M("0.5"), M(2), M(3)]:
    ACv, ALv, Lv = M("1.3"), M("0.7"), M("1.9")
    s1, w1, V1 = pathvals(M(10) ** 400, M(1), sigv)
    wstar = ALv * (ACv * 1 / (ALv * Lv)) ** (1 / sigv)
    close(w1, wstar, f"row p=1 wage -> w*(1) sigma={sigv}", rel=M("1e-30"))
    ok(s1 < M(10) ** -50, f"row p=1 share -> 0 sigma={sigv}")
    s1, w1, V1 = pathvals(M(10) ** 400, M("1.25"), sigv)
    ok(w1 < M(10) ** -20 and s1 < M(10) ** -50, f"row p>1 collapse sigma={sigv}")
    close(V1, ACv, f"row p>1 V -> A_C sigma={sigv}", rel=M("1e-20"))
    s1, w1, V1 = pathvals(M(10) ** 400, M("0.5"), sigv)
    if sigv > 1:
        ok(s1 < M(10) ** -50 and w1 > M(10) ** 20, f"substitutes: share->0 automatically, wage->inf sigma={sigv}")
# log path eps = log C / C
for sigv in [M("0.5"), M(2)]:
    Cv = M(10) ** 300
    ev = mlog(Cv) / Cv
    y, w, _, _ = prim(Cv, M(1), M(1), M(1), ev, sigv)
    ok(w / y < M(10) ** -100 and w > M(10) ** 0, f"eps=logC/C: share->0, wage diverges (slowly) sigma={sigv}")
# intro experiment: C x4, eps /2 at sigma=1/2 -> eta constant; eps /4 -> zeta constant
sigv = M("0.5")
for n in [50, 100]:
    Cv, ev = 4 ** M(n), M("0.5") * 2 ** M(-n)
    y, w, _, _ = prim(Cv, M(1), M(1), M(1), ev, sigv)
    ok(M("0.01") < w / y < M("0.99"), f"intro: halving keeps share interior n={n}")
    Cv, ev = 4 ** M(n), M("0.5") * 4 ** M(-n)
    y, w, _, _ = prim(Cv, M(1), M(1), M(1), ev, sigv)
    close(w, (M("0.5")) ** 2, f"intro: quartering gives finite wage w*(m=1/2) n={n}", rel=M("1e-20"))
    uq = (ev * Cv ** (1 - sigv)) ** 2  # u = B eta^q with B = 1, q = 2
    close(w / y, uq / ((1 - ev) ** 2 + uq), f"intro: quartering share = u/(a+u) -> 0 n={n}", rel=M("1e-20"))
    ok(w / y < M(4) ** (-n), f"intro: quartering share below 4^-n n={n}")
# Theorem 4: eta -> inf (complements) gives s_L -> 1 and w -> inf; Theorem 5: zeta -> inf w -> inf
section("7. Theorem 6 sign rule: finite-difference derivative and cutoff grid")


def logwage(thv, sigv, Xv, Hv):
    # C = L = 1 normalisation as in Lean: effective totals X, H
    e = 1 - thv
    xC, xL = Xv / thv, Hv / e
    if sigv == 1:
        y = xC ** thv * xL ** e
        return mlog(e * y)  # w = eps Y / L, L = 1
    rv = 1 - 1 / mpf(sigv)
    y = (thv * xC ** rv + e * xL ** rv) ** (1 / rv)
    return mlog(Hv * (e * y / Hv) ** (1 / mpf(sigv)))  # A_L(eps Y/H)^q with A_L L = H, L = 1


neg_always = 0
for sigv in [M("0.3"), M("0.5"), M("0.9"), M(1), M("1.25"), M(2), M(4)]:
    for thv in [M("0.1"), M("0.3"), M("0.5"), M("0.7"), M("0.95")]:
        e = 1 - thv
        for Xv in [M("0.01"), M("0.5"), M(2), M(30), M(10) ** 4]:
            Hv = M(1)
            fd = mdiff(lambda tt: logwage(tt, sigv, Xv, Hv), thv)
            zv = (Xv / thv) / (Hv / e)
            if sigv == 1:
                close(fd, mlog(zv) - 1 / e, f"Cobb-Douglas derivative th={thv}")
                ok((fd > 0) == (zv > mexp(1 / e)), "CD cutoff exp(1/eps)")
                continue
            rv = 1 - 1 / sigv
            qv = 1 / sigv
            formula = qv / (rv * e) * ((e - rv) * zv ** rv - e) / (thv * zv ** rv + e)
            close(fd, formula, f"impact formula sigma={sigv} th={thv} X={Xv}", rel=M("1e-30"))
            if e > rv:
                zs = (e / (e - rv)) ** (1 / rv)
                ok((fd > 0) == (zv > zs) and (fd < 0) == (zv < zs), f"sign = sign(z - z*) sigma={sigv} th={thv}")
            else:
                ok(fd < 0, f"always falls when eps<=rho sigma={sigv} th={thv}")
                neg_always += 1
# boundary eps = rho exactly: sigma = 2, theta = 1/2
sigv, thv = M(2), M("0.5")
for Xv in [M(10) ** 6, M(10) ** 30]:
    fd = mdiff(lambda tt: logwage(tt, sigv, Xv, M(1)), thv)
    ok(fd < 0, "edge eps = rho: strictly negative even at huge intensity")
# halfImpact witness and z*=1+1/eps
sigv, thv = M("0.5"), M("0.5")
for zv, sgn in [(M(2), -1), (M(4), 1)]:
    Xv = zv * thv / (1 - thv)  # H = 1
    fd = mdiff(lambda tt: logwage(tt, sigv, Xv, M(1)), thv)
    ok((fd > 0) == (sgn > 0), f"sigma=1/2 theta=1/2 z={zv} sign {sgn}")
for e in [M("0.1"), M("0.37"), M("0.8")]:
    close((e / (e + 1)) ** (-1), 1 + 1 / e, "sigma=1/2: z* = 1 + 1/eps")
# rho -> 0 continuity of the formula to log z - 1/eps
for e, zv in [(M("0.4"), M(3)), (M("0.7"), M("0.2"))]:
    rv = M("1e-30")
    f = (1 - rv) / (rv * e) * ((e - rv) * zv ** rv - e) / ((1 - e) * zv ** rv + e)
    close(f, mlog(zv) - 1 / e, "CES formula -> CD formula as rho -> 0", rel=M("1e-25"))
# collapse region: z = A_C zeta/(theta H) -> 0
section("8. Compute recursion (Theorem 7)")


def run_rec(av, bv, rv, k, d, c0, n):
    c = mpf(c0)
    seq = [c]
    for _ in range(n):
        c = (1 - d) * c + k * (av * c ** rv + bv) ** (1 / rv)
        seq.append(c)
    return seq


cases = 0
for _ in range(120):
    rv = M(random.choice(["-3", "-1", "-0.5", "-0.1", "0.1", "0.4", "0.7"]))
    av, bv = M(random.uniform(0.2, 3)), M(random.uniform(0.2, 3))
    k, d = M(random.uniform(0.05, 0.6)), M(random.uniform(0.02, 0.5))
    gam = k * av ** (1 / rv)
    c0 = M(10) ** random.uniform(-2, 2)
    has_fp = av < (d / k) ** rv
    # boundary equivalence
    ok(has_fp == ((gam < d) if rv > 0 else (gam > d)), "gamma boundary <-> a < (delta/k)^rho")
    if has_fp:
        cs = (bv / ((d / k) ** rv - av)) ** (1 / rv)
        F = (1 - d) * cs + k * (av * cs ** rv + bv) ** (1 / rv)
        close(F, cs, "C* is a fixed point", rel=M("1e-50"))
        seq = run_rec(av, bv, rv, k, d, c0, 4000)
        mono = all(x <= y for x, y in zip(seq, seq[1:])) or all(x >= y for x, y in zip(seq, seq[1:]))
        ok(mono, "monotone path")
        ok(abs(seq[-1] - cs) < M("1e-6") * cs, f"converges to C* rho={rv}")
    elif rv < 0:
        seq = run_rec(av, bv, rv, k, d, c0, 6000)
        ok(all(x > y for x, y in zip(seq, seq[1:])), "complements, gamma<=delta: strictly decreasing")
        ok(seq[-1] < seq[0] * M("1e-3") or seq[-1] < M("1e-2"), "decreasing towards zero")
    else:
        seq = run_rec(av, bv, rv, k, d, c0, 300)
        ok(all(seq[n] >= c0 * (1 + gam - d) ** n * (1 - M("1e-60")) for n in range(len(seq))), "geometric lower bound")
        ok(seq[-1] > seq[0], "takeoff increasing")
    if rv < 0:
        seq = run_rec(av, bv, rv, k, d, c0, 2000)
        Mx = max(c0, k * bv ** (1 / rv) / d)
        ok(all(x <= Mx * (1 + M("1e-60")) for x in seq), "uniform trap bound max(C0, kYmax/delta)")
    cases += 1
print("random recursions:", cases)
# critical gamma = delta cases (slow): complements extinct, substitutes take off
seq = run_rec(M(1), M(1), M(-1), M("0.5"), M("0.5"), M(1), 20000)
ok(all(x > y for x, y in zip(seq, seq[1:])) and seq[-1] < M("0.01"), "boundary example k=delta=1/2: shrinks to 0")
seq = run_rec(M(1), M(1), M(-1), M("0.5"), M("0.25"), M(5), 4000)
close(seq[-1], 1, "boundary example delta=1/4: steady state 1", rel=M("1e-20"))
seq = run_rec(M(1), M(1), M("0.5"), M("0.5"), M("0.5"), M(1), 4000)
ok(all(x < y for x, y in zip(seq, seq[1:])) and seq[-1] > 10 ** 4, "substitutes at gamma=delta: takeoff")
# boundary example parameters
rv, thv, ACv, Hv = M(-1), M("0.5"), M("0.25"), M("0.25")
close(thv ** (1 - rv) * ACv ** rv, 1, "boundary example a = 1")
close((1 - thv) ** (1 - rv) * Hv ** rv, 1, "boundary example b = 1")

section("9. Compute dividend (Theorem 8)")
for sigv in [M("0.5"), M(2)]:
    prev = None
    for ex in [20, 60, 120, 240]:
        Cv = M(10) ** ex
        ev = Cv ** M("-1.25")
        y, w, R, _ = prim(Cv, M(1), M(1), M(1), ev, sigv)
        K = R * Cv / 1
        close(w + K, y, "Y/L = w + K")
        tau = max(M(0), (1 - w) / K)
        ok(w + tau * K >= 1 - M("1e-80"), "tau_min funds the floor")
        if prev is not None:
            ok(tau < prev, "tau_min decreasing to 0")
        prev = tau
        # C tau_min -> fL/A_C = 1; the gap is O(w) (w ~ C^{-1/8} at sigma=2, p=1.25: slow)
        ok(abs(Cv * tau - 1) <= 2 * w + M(10) ** (-ex // 2), f"C tau_min -> fL/A_C, gap O(w) sigma={sigv} C=1e{ex} [{float(Cv*tau)}]")
    close(tau * K, 1, "tau_min K -> f", rel=M("1e-30"))
# feasibility equivalence on random draws
for _ in range(200):
    w, K, f = M(random.uniform(0, 3)), M(random.uniform(0.01, 3)), M(random.uniform(0, 5))
    tau = max(M(0), (f - w) / K)
    ok((tau <= 1) == (f <= w + K), "rate in [0,1] iff f <= w + K")

section("10. Quantitative table (numbers.tex) recomputed from primitives")


def fmt(x):
    x = mpf(x)
    if x == 0:
        return "0"
    s = f"{float(x):.5g}"
    return s


rows = []
for sigv in [M("0.5"), M(2)]:
    for p in [M("0.25"), M("0.5"), M("0.75"), M(1), M("1.25")]:
        Cv = M(10) ** 8
        ev = Cv ** (-p)
        y, w, R, _ = prim(Cv, M(1), M(1), M(1), ev, sigv)
        K = R * Cv
        tau = max(M(0), (1 - w) / K)
        rows.append((fmt(sigv), fmt(p), fmt(w / y), fmt(w), fmt(y / Cv), fmt(tau)))
        print(" & ".join(rows[-1]))
shipped = []
for line in open("numbers.tex"):
    line = line.strip().rstrip("\\").strip()
    if line:
        shipped.append(tuple(c.strip() for c in line.split("&")))
ok(len(shipped) == len(rows), "numbers.tex row count")
for mine, theirs in zip(rows, shipped):
    agree = True
    for x, y in zip(mine, theirs):
        if x != y:
            try:
                agree &= abs(float(x) - float(y)) <= 1e-4 * max(abs(float(x)), abs(float(y)), 1e-300)
            except ValueError:
                agree = False
    ok(agree, f"table row matches {mine} vs {theirs}")
# narrative claims about the table
ok(abs(float(rows[0][3]) - float(rows[2][3])) < 1, "sigma=1/2: rows 1 and 3 wage almost equal")
ok(float(rows[1][3]) > float(rows[0][3]), "balanced exponent wage exceeds both")
ok(abs(float(rows[9][3]) / float(rows[4][3]) - 1000) < 1, "p=1.25: substitutes wage 1000x")
ok(abs(float(rows[2][2]) - 1e-4) < 1e-6, "row 3 share ~ 1e-4")

print("\n==== SUMMARY ====")
print("checks passed:", PASS)
print("checks failed:", len(FAIL))
if FAIL:
    for f_ in FAIL:
        print("  -", f_)
    raise SystemExit(1)
print("ALL INDEPENDENT CHECKS PASSED")
