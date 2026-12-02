"""B10-3 (v2.7): the shared-phosphatase MAPK cascade of Corollary 26 as a composed network of the General Kernel
Reduction Lemma: KKK single cycle (E1, E2) -> KK dual (kinase KKKp, phosphatase P) -> K dual (kinase KKpp, phosphatase P).

* composition: the Lemma 8 identity between the cascade and its parts (upstream single cycle, downstream pair module
  standalone and with its input clamped), exact in all variables;
* unsafe side: the leading coefficient of (-1)^r e_r prod x = prod sigma prod D * F along the one-parameter family of
  the archive's mapk_lead.py (weights restated below; nothing under code/ is read), computed exactly in Q[s, W].
"""
from fractions import Fraction
import flint
from compose import Net, ring, names_of, gen
from shared import F_W

FAM = {'KKK': ['KKK', 'KKKp'], 'KK': ['KK', 'KKp', 'KKpp'], 'K': ['K', 'Kp', 'Kpp']}
UP = [('E1', 'KKK', 'KKKp'), ('E2', 'KKKp', 'KKK')]
PAIR = [('KKKp', 'KK', 'KKp'), ('KKKp', 'KKp', 'KKpp'), ('P', 'KKpp', 'KKp'), ('P', 'KKp', 'KK'),
        ('KKpp', 'K', 'Kp'), ('KKpp', 'Kp', 'Kpp'), ('P', 'Kpp', 'Kp'), ('P', 'Kp', 'K')]
ROUTES = UP + PAIR

# the family of the unsafe side: concentrations s^w (enzymes: free part u_E = s^w, complexes s^w), and for every reaction
# forward flux 1 + s^w'/2, backward flux s^w'/2 (net flux 1 on every reaction: a steady state for every s)
WX = {'P:KKp': -27, 'K': 100, 'Kpp': 0, 'P:Kpp': 37, 'KKK': -100,
      'u_E1': 0, 'u_E2': 0, 'u_KKKp': 80, 'u_P': -100, 'u_KKpp': -90}
DEFAULT_WX = -100


def wrate(route):
    """(binding, catalysis) exponents of a route"""
    e, s, q = route
    return -100, (100 if (e, s, q) == ('P', 'KKp', 'KK') else -100)


def nets():
    return (Net(FAM, ROUTES), Net({'KKK': FAM['KKK']}, UP),
            Net({'KK': FAM['KK'], 'K': FAM['K']}, PAIR), Net({'KK': FAM['KK'], 'K': FAM['K']}, PAIR, ('KKKp',)))


def leading_coefficient(N, ctx, F):
    """leading term in s of prod sigma prod D * F along the family, F the unsubstituted det(L X R~) (the loading
    substitution x_E = u_E + W * (complexes of E) is applied here, with the family values); returns (exponent,
    {W-power: Fraction}) with the exponent in units of s, shifted back"""
    S = flint.fmpq_poly([0, 1])
    def mono(k, c=1):
        c = Fraction(c)
        return flint.fmpq_poly([0] * k + [flint.fmpq(c.numerator, c.denominator)])
    fl = {}
    for (e, s, q), c in zip(N.routes, N.cpl):
        wb, wc = wrate((e, s, q))
        # fluxes scaled by s^100: f = s^100 + s^(w+100)/2, b = s^(w+100)/2
        f1 = mono(100) + mono(wb + 100, Fraction(1, 2)); b1 = mono(wb + 100, Fraction(1, 2))
        f2 = mono(100) + mono(wc + 100, Fraction(1, 2)); b2 = mono(wc + 100, Fraction(1, 2))
        fl[c] = dict(f1=f1, b1=b1, f2=f2, b2=b2, sig=f1 + b2)
    Nst, vnum = {}, {}
    for st in N.steps:
        kin, pho = N.step_routes(st)
        rs = kin + pho
        tot = flint.fmpq_poly([0])
        for c in kin:
            t = fl[c]['b1'] * fl[c]['b2']
            for o in rs:
                if o != c: t *= fl[o]['sig']
            tot += t
        for c in pho:
            t = fl[c]['f1'] * fl[c]['f2']
            for o in rs:
                if o != c: t *= fl[o]['sig']
            tot += t
        Nst[st] = tot
        for c in kin:                       # v_c = J / D = s^100 * prod_step sigma / N_step  (J scaled by s^100)
            t = mono(100)
            for o in rs: t *= fl[o]['sig']
            vnum[c] = (st, t)
    names = list(ctx.names())
    vpos = {names.index(str(N.v[c])): c for c in N.v}
    apos = {names.index(str(N.al[c])): c for c in N.cpl}
    enz = {c.split(':')[0] for c in N.cpl} - set(N.clamped)
    xval = {}                                  # species -> [poly of W^0, poly of W^1] (exponents shifted by +100)
    for sname in N.species:
        if sname in enz:
            w0 = mono(WX.get('u_' + sname, DEFAULT_WX) + 100)
            w1 = sum((mono(WX.get(c, DEFAULT_WX) + 100) for c in N.cpl if c.split(':')[0] == sname), flint.fmpq_poly([0]))
            xval[names.index('x_' + sname)] = [w0, w1]
        else:
            xval[names.index('x_' + sname)] = [mono(WX.get(sname, DEFAULT_WX) + 100)]
    total = {}
    pref_cache = {}
    for m, coef in F.terms():
        assert all(m[i] <= 1 for i in list(vpos) + list(apos) + list(xval))
        vk = tuple(sorted(vpos[i] for i in vpos if m[i]))
        ak = tuple(sorted(apos[i] for i in apos if m[i]))
        key = (vk, ak)
        if key not in pref_cache:
            pref = flint.fmpq_poly([1])
            used = {vnum[c][0] for c in vk}
            for st in N.steps:
                if st not in used: pref *= Nst[st]
            for c in vk: pref *= vnum[c][1]
            for c in N.cpl: pref *= fl[c]['f1'] if c in ak else fl[c]['sig']
            pref_cache[key] = pref
        byW = [pref_cache[key] * int(coef)]
        for i, val in xval.items():
            if m[i]:
                nb = [flint.fmpq_poly([0])] * (len(byW) + len(val) - 1)
                for a_, pa in enumerate(byW):
                    for b_, pb in enumerate(val):
                        nb[a_ + b_] = nb[a_ + b_] + pa * pb
                byW = nb
        for w, pw in enumerate(byW):
            total[w] = total.get(w, flint.fmpq_poly([0])) + pw
    deg = max(p.degree() for p in total.values() if p != 0)
    lead = {w: Fraction(int(p[deg].p), int(p[deg].q)) if p.degree() >= deg else Fraction(0) for w, p in total.items()}
    # divide by the leading coefficient of prod sigma (the extra factor), and undo the shifts of the exponents
    ps = flint.fmpq_poly([1])
    for c in N.cpl:
        ps *= fl[c]['sig']
    lc = Fraction(int(ps[ps.degree()].p), int(ps[ps.degree()].q))
    return deg - ps.degree(), {w: v / lc for w, v in lead.items() if v != 0}
