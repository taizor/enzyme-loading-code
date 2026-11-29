"""Fig. 6: the bistable MAPK switch of Section 7 (one phosphatase P on the MEK and ERK tiers).

Rate constants: the data file given as second argument, by default counterexample_mapk_thermo.json (equal cycle
affinities, written by mapk_thermo_variant.py from counterexample_mapk_sharedP.json, which mapk_dyn.py writes).  All other totals are kept at their
values in that file; the total of the shared phosphatase P is varied.
(a) steady states: ERKpp / total ERK against the total of P (pseudo-arclength continuation in log coordinates,
    stability from the eigenvalues of the Jacobian on the stoichiometric class);
(b) loading (bound / free) of every enzyme at the saddle of the archived state, against 1 (half bound) and 1/7.
Usage: python3 fig_mapk_switch.py [outfile.pdf [data.json]]
"""
import sys, json
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from famlaws import build_ext, family_laws

INK, INK2 = "#191919", "#666666"
STAB, UNST, MARK = "#257de0", "#f47230", "#191919"

DATA = sys.argv[2] if len(sys.argv) > 2 else "counterexample_mapk_thermo.json"
d = json.load(open(DATA))
conv = [tuple(c) for c in d["conversions"]]
crn, sp = build_ext(conv)
assert list(sp) == d["species"]
L, _, _ = family_laws(crn)
from fractions import Fraction
kp, km, X0 = (np.array([float(Fraction(str(v))) for v in d[k]]) for k in ("kplus", "kminus", "x"))   # exact rationals as strings
S, nup, num = crn.S, crn.nu_p, crn.nu_m
Q = crn.Q                                   # basis of the stoichiometric subspace (columns)
iE1 = [i for i in range(L.shape[0]) if L[i, sp.index("P")] > .5][0]   # law of the varied total
iK = [i for i in range(L.shape[0]) if L[i, sp.index("K")] > .5][0]
T0 = L @ X0


def rate(x):
    return kp * np.prod(x[:, None] ** nup, 0) - km * np.prod(x[:, None] ** num, 0)


def G(z):
    """z = (log x, log total P)."""
    x = np.exp(z[:-1]); T = T0.copy(); T[iE1] = np.exp(z[-1])
    return np.concatenate([Q.T @ S @ rate(x),
                           (L @ x - T) / T])


def jac(z, h=1e-7):
    g0 = G(z); Jm = np.empty((len(g0), len(z)))
    for k in range(len(z)):
        dz = np.zeros(len(z)); dz[k] = h
        Jm[:, k] = (G(z + dz) - g0) / h
    return Jm


def stable(x):
    M = S @ ((kp * np.prod(x[:, None] ** nup, 0))[:, None] * nup.T - (km * np.prod(x[:, None] ** num, 0))[:, None] * num.T) / x[None, :]
    w = np.linalg.eigvals(Q.T @ M @ Q)
    return w.real.max() < 0, int(np.sum(w.real > 0))


def newton(z, tang=None, z0=None, ds=None):
    for _ in range(40):
        g = G(z); Jm = jac(z)
        if tang is not None:
            g = np.append(g, tang @ (z - z0) - ds); Jm = np.vstack([Jm, tang])
        dz = np.linalg.lstsq(Jm, -g, rcond=None)[0]
        z = z + dz
        if np.abs(dz).max() < 1e-11: return z, True
    return z, False


def branch(z, direction, steps=900, ds=0.02):
    pts = [z.copy()]
    Jm = jac(z); _, _, Vt = np.linalg.svd(Jm); t = Vt[-1] * np.sign(Vt[-1][-1]) * direction
    for _ in range(steps):
        zp = z + ds * t
        zn, ok = newton(zp, t, z, ds)
        if not ok:
            ds /= 2
            if ds < 1e-6: break
            continue
        Jm = jac(zn); _, _, Vt = np.linalg.svd(Jm); tn = Vt[-1]
        if tn @ t < 0: tn = -tn
        z, t = zn, tn; pts.append(z.copy())
        if abs(z[-1] - np.log(T0[iE1])) > 4.5: break
        ds = min(ds * 1.3, 0.05)
    return pts


def main(out):
    z0 = np.append(np.log(X0), np.log(T0[iE1]))
    assert np.abs(G(z0)).max() < 1e-9
    left = branch(z0, -1)[::-1]; i0 = len(left) - 1
    pts = left + branch(z0, +1)[1:]
    E1 = np.array([np.exp(p[-1]) for p in pts])
    frac = np.array([np.exp(p[sp.index("Kpp")]) / (L[iK] @ np.exp(p[:-1])) for p in pts])
    stv = [stable(np.exp(p[:-1])) for p in pts]
    st = np.array([v[0] for v in stv])
    print("eigenvalues with positive real part on the unstable branch:", sorted(set(v[1] for v in stv if not v[0])))
    nfold = int(np.sum(st[1:] != st[:-1]))
    print(f"{len(pts)} points; P total range {E1.min():.3g}..{E1.max():.3g}; stability changes {nfold}")
    plt.rcParams.update({"font.size": 9, "font.family": "sans-serif", "font.sans-serif": ["Liberation Sans", "Arial", "Helvetica"], "mathtext.fontset": "custom", "mathtext.rm": "Liberation Sans", "mathtext.it": "Liberation Sans:italic", "mathtext.bf": "Liberation Sans:bold", "mathtext.cal": "Liberation Sans", "pdf.fonttype": 42, "axes.edgecolor": INK2,
                         "xtick.color": INK2, "ytick.color": INK2, "axes.labelcolor": INK})
    fig, ax = plt.subplots(1, 2, figsize=(6.3, 3.0), gridspec_kw=dict(width_ratios=[1.45, 1]))
    a = ax[0]
    seg = 0
    for k in range(1, len(pts) + 1):
        if k == len(pts) or st[k] != st[seg]:
            a.plot(E1[seg:k + 1 if k < len(pts) else k], frac[seg:k + 1 if k < len(pts) else k],
                   color=STAB if st[seg] else UNST, lw=2 if st[seg] else 1.6,
                   ls="-" if st[seg] else (0, (4, 2)))
            seg = k
    # the archived parameter point: off, saddle, on
    e1 = T0[iE1]
    a.axvline(e1, color=INK2, lw=0.8, ls=":")
    a.plot([E1[i0]], [frac[i0]], "o", ms=6, mfc="white", mec=MARK, mew=1.4, zorder=5)
    a.set_xscale("log"); a.set_yscale("log"); a.set_xlim(6, 60); a.set_ylim(3e-4, 1.5)
    a.set_xticks([6, 10, 20, 40, 60]); a.set_xticklabels(["6", "10", "20", "40", "60"]); a.minorticks_off()
    folds = [E1[k] for k in range(1, len(st)) if st[k] != st[k - 1]]
    print("folds at P total", [round(f, 3) for f in folds], "archived", round(e1, 3))
    a.set_xlabel("total of the shared phosphatase P"); a.set_ylabel("ERKpp / total ERK")
    a.plot([], [], color=STAB, lw=2, label="stable"); a.plot([], [], color=UNST, lw=1.6, ls=(0, (4, 2)), label="unstable (saddle)")
    a.plot([], [], "o", ms=6, mfc="white", mec=MARK, mew=1.4, label="certified saddle")
    a.legend(frameon=False, fontsize=8, loc="lower right")
    a.set_title("(a)", loc="left", fontsize=9)
    # (b) loadings at the saddle
    b = ax[1]
    enz = ["E1", "E2", "KKKp", "KKpp", "P"]
    names = {"E1": "E1", "E2": "E2", "KKKp": "MAPKKK*", "KKpp": "MEKpp", "P": "P"}
    lo = [sum(X0[sp.index(q)] for q in sp if q.startswith(E + ":")) / X0[sp.index(E)] for E in enz]
    y = np.arange(len(enz))
    b.barh(y, lo, height=0.55, color=STAB)
    for yi, v in zip(y, lo):
        b.text(max(v, 1 / 7) + 0.012, yi, f"{v:.3f}", va="center", fontsize=8, color=INK)   # clear of the 1/7 line
    b.axvline(1.0, color=INK, lw=1.0, ls=(0, (4, 2))); b.text(0.98, len(enz) - 0.45, "half bound (1)", ha="right", fontsize=8)
    b.axvline(1 / 7, color=INK2, lw=1.0, ls=":"); b.text(1 / 7 + 0.01, len(enz) - 0.45, "1/7", ha="left", fontsize=8)
    b.set_yticks(y); b.set_yticklabels([names[e] for e in enz]); b.set_xlim(0, 1.05)
    b.set_xlabel("loading at the saddle (bound / free)"); b.set_ylim(-0.6, len(enz) - 0.1)
    b.set_title("(b)", loc="left", fontsize=9)
    for s in ("top", "right"):
        a.spines[s].set_visible(False); b.spines[s].set_visible(False)
    fig.tight_layout()
    fig.savefig(out)
    print("loadings", dict(zip(enz, np.round(lo, 4))))
    print("written", out)


if __name__ == "__main__":
    main(sys.argv[1] if len(sys.argv) > 1 else "fig_mapk_switch.pdf")
