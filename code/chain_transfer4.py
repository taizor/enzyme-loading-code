"""Explicit 4-state transfer matrices for TIGHT chain coefficients (one phosphatase), checked against the universal
formulas (casc_univ_se engine).

Coordinates (unimodular change of the row side): y_0 = z_E1, w = z_P, y_{t+1} = z_{K_{t+1}}, y_T = (k-1) y_{T-1} - k w + F_{T-1}.
Every object of tier t has law in {F_{t-1}, F_t, e1} (F_{-1} := e0) and row in {y_t, y_{t+1}, w}:
   K_t (K_0 = E1): law F_{t-1}, row y_t;   P: law e1, row w;
   X^t:  law F_t,            row xi (y_t - w) + y_{t+1}
   KX^t: law F_t + F_{t-1},  row xi (y_t - w) + y_t + y_{t+1}   (carrier K_t, factor W)
   PX^t: law F_t + e1,       row xi (y_t - w) + y_t + y_{t+1}   (carrier P,   factor W),     xi = position - kappa_t.
Laplace at each cut: the left block uses law rows {e0, F_0..F_{t-1}} + one of {F_t, e1} and columns {y_0..y_t} + one of
{y_{t+1}, w}.  States: law F (e1 unused) / E (used), row Y (w unused) / V (used); rows ordered e0, F_0.., e1 last and
columns y_0.., w last, so every variable after the switch carries a factor -1.
Usage: python3 chain_transfer4.py Tmax"""
import sys, itertools, sympy as sp
from chain_xi import coef_xi, sigma
W = sp.Symbol("W")
ST = [("F", "Y"), ("F", "V"), ("E", "Y"), ("E", "V")]
def lam(opt):      # 2x2 law transfer (from, to) over F/E
    kind, carrier = opt
    if kind == "X": return sp.Matrix([[1, 0], [0, 0]])
    if kind == "KX": return sp.Matrix([[1, 0], [0, -1]]) if not carrier else sp.Matrix([[0, 0], [0, -1]])
    if kind == "PX": return sp.Matrix([[1, 1], [0, 0]]) if not carrier else sp.Matrix([[0, 1], [0, 0]])
def rho(opt, xi):  # 2x2 row transfer over Y/V
    kind, carrier = opt
    if kind == "X": return sp.Matrix([[1, -xi], [0, -xi]])
    if not carrier: return sp.Matrix([[1, -xi], [0, -(xi + 1)]])
    if kind == "KX": return sp.Matrix([[0, 0], [0, -1]])
    return sp.Matrix([[0, 1], [0, 0]])
def kron(a, b): return sp.Matrix(4, 4, lambda i, j: a[i // 2, j // 2] * b[i % 2, j % 2])
def A(kind, xi):
    M = kron(lam((kind, False)), rho((kind, False), xi))
    if kind != "X": M += W * kron(lam((kind, True)), rho((kind, True), xi))
    return M
# --- boundary blocks: generic small determinants -------------------------------------------------------------------
def vecs(kind, t, xi, carrier):
    """(law dict, row dict) of one column option; keys 'e0','F<t>','e1' / 'y<t>','w'."""
    Fm = "e0" if t == 0 else f"F{t - 1}"
    if carrier:
        return ({Fm: 1}, {f"y{t}": 1}) if kind == "KX" else ({"e1": 1}, {"w": 1})
    if kind == "u": return ({Fm: 1}, {f"y{t}": 1})            # u of the kinase of tier t (u_E1 for t = 0)
    law = {f"F{t}": 1}
    if kind == "KX": law[Fm] = 1
    if kind == "PX": law["e1"] = 1
    row = {f"y{t}": xi + (0 if kind == "X" else 1), "w": -xi, f"y{t + 1}": 1}
    return law, row
def block(vars_, t, lrows, ccols):
    """sum over own/carrier options of W^k det(law minor) det(row minor), variables in the given order."""
    tot = 0
    opts = [[(False, 0)] + ([(True, 1)] if k in ("KX", "PX") else []) for k, _ in vars_]
    for ch in itertools.product(*opts):
        cs = [vecs(k, t, xi, c) for (k, xi), (c, _) in zip(vars_, ch)]
        L = sp.Matrix(len(lrows), len(cs), lambda i, j: cs[j][0].get(lrows[i], 0))
        R = sp.Matrix(len(ccols), len(cs), lambda i, j: cs[j][1].get(ccols[i], 0))
        tot += W ** sum(p for _, p in ch) * L.det() * R.det()
    return sp.expand(tot)
def left_vec(E0, xi0):
    out = []
    for a, b in ST:
        lr = ["e0", "F0" if a == "F" else "e1"]; cc = ["y0", "y1" if b == "Y" else "w"]
        out.append(block([(k, x) for k, x in zip(E0, xi0)], 0, lr, cc))
    return sp.Matrix([out])
def right_vec(EL, xiL, T):
    t = T - 1; out = []
    for a, b in ST:
        lr = [f"F{t}", "e1"] if a == "F" else [f"F{t - 1}", f"F{t}"]
        cc = [f"y{t + 1}", "w"] if b == "Y" else [f"y{t}", f"y{t + 1}"]
        out.append(block([(k, x) for k, x in zip(EL, xiL)], t, lr, cc))
    return sp.Matrix(out)
def transfer_coef(T, E0, kinds, EL, xi0, xis, xiL):
    v = left_vec(E0, xi0)
    for k, x in zip(kinds, xis): v = v * A(k, x)
    return sp.expand((v * right_vec(EL, xiL, T))[0])
if __name__ == "__main__":
    Tmax = int(sys.argv[1])
    E0s = {"uPX": ["u", "PX"], "XKX": ["X", "KX"], "uX": ["u", "X"], "uKX": ["u", "KX"], "XPX": ["X", "PX"], "KXPX": ["KX", "PX"]}
    ELs = {"XPX": ["X", "PX"], "KXPX": ["KX", "PX"], "XKX": ["X", "KX"]}
    def mk(T, names, tier):
        out = []
        for k in names: out.append(("u", "E1") if k == "u" else (k, tier, 1))
        return tuple(out)
    tot = 0; ok = 0; ratios = set()
    for T in range(3, Tmax + 1):
        sig = sigma(T)
        for (e0n, E0), (eLn, EL) in itertools.product(E0s.items(), ELs.items()):
            for kinds in itertools.product(["X", "KX", "PX"], repeat=T - 2):
                c, leak = coef_xi(T, mk(T, E0, 0), kinds, mk(T, EL, T - 1), sig)
                c = sp.expand(sp.sympify(str(c)))
                # tier-0 / last-tier deviation symbols
                sub = {}
                xi0 = []
                for k in E0:
                    if k == "u": xi0.append(0); continue
                    s = sp.Symbol(f"{ {'X': 'x', 'KX': 'p', 'PX': 'q'}[k] }0_1"); xi0.append(s - sp.Symbol("k0"))
                xiL = [sp.Symbol(f"{ {'X': 'x', 'KX': 'p', 'PX': 'q'}[k] }{T - 1}_1") for k in EL]
                xis = [sp.Symbol(f"xi{t}") for t in range(1, T - 1)]
                tc = transfer_coef(T, E0, kinds, EL, xi0, xis, xiL)
                tot += 1
                if c == 0 and tc == 0: ok += 1; continue
                r = sp.cancel(c / tc) if tc != 0 else None
                if r is not None and r.is_number: ok += 1; ratios.add(int(r))
                else: print("MISMATCH", T, e0n, kinds, eLn, "\n   univ ", c, "\n   trans", tc)
        print(f"T <= {T}: {ok}/{tot} agree (ratios {ratios})", flush=True)
