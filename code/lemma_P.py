"""Phase-shift lemmas for (A), pointwise tests.  KX-only paths from the d-start (v0 = n0 - 1, form +/-), letters
g,m (flips), h,k (keeps), final form - (m-end readout (n+1)v at the last tier).
kappa_eff = #keeps + [start form -].  Even: compare with C = d (gm)... from + start.  Odd: X at the FIRST keep."""
import random, sys
g=lambda v,n:(n+1)*v+2*n; m=lambda v,n:(n+1)*v; h=lambda v,n:(n-1)*(v+2); k=lambda v,n:(n-1)*v-2
f=lambda v,n:n*(v+2); f0=lambda v,n:n*v
def run(fm, signs, ns, v):
    for s,n in zip(signs,ns):
        if fm==1: v = g(v,n) if s==1 else h(v,n)
        else: v = m(v,n) if s==1 else k(v,n)
        if s==1: fm=-fm
    return v,fm
def alt(fm, ns, v):
    for n in ns:
        v = g(v,n) if fm==1 else m(v,n); fm=-fm
    return v,fm
def x_first(sf, signs, ns, n0, nend):
    """word with the X at the first keep (or the start d if the start is -), pure alternation elsewhere; end form -,
    then m-end.  Returns the word value (the readout of the word = its K)."""
    if sf == -1:     # X = the start d: word d m (gm)...: -start alternation
        v, fm = alt(-1, ns, n0 - 1)
        return m(v, nend) if fm == -1 else None
    p = signs.index(-1)
    v, fm = alt(1, ns[:p], n0)          # prefix (gm)... from +start, NO d
    npx = ns[p]
    v = (f(v, npx) if fm == 1 else f0(v, npx)) - 1        # X tier: f d (+form) or f0 d (-form)
    rest = ns[p + 1:]
    # after X choose form so that the alternation ends in -form
    want = -1 if len(rest) % 2 == 0 else 1
    v, fm = alt(want, rest, v); assert fm == -1
    return m(v, nend)
random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
st = {"even": [0, 0], "odd": [0, 0]}; ex = None
for tr in range(300000):
    L = random.randint(1, 8); ns = [random.randint(1, 9) for _ in range(L)]; n0 = random.randint(1, 12); nend = random.randint(1, 9)
    sf = random.choice([1, -1]); signs = [random.choice([1, -1]) for _ in range(L)]
    vO, fO = run(sf, signs, ns, n0 - 1)
    if fO != -1: continue
    R = m(vO, nend); keff = signs.count(-1) + (sf == -1)
    if keff % 2 == 0:
        vC, fC = alt(1, ns, n0 - 1); W = m(vC, nend); key = "even"
    else:
        W = x_first(sf, signs, ns, n0, nend); key = "odd"
    st[key][1] += 1
    if R > W + 1e-9:
        st[key][0] += 1
        if ex is None: ex = (sf, signs, ns, n0, nend, R, W)
print(st, ex)
