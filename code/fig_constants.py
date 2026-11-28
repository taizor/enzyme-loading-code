"""Fig. 3: the critical constants of the forward and the reversed mechanism against the upstream cycle size.

a = n_down (n_up + 2) - 1 (Theorem 11) for n_down = 1 and 2, and W_rev = largest root of
c(W) = W^2 - 3 (n_up - 1) W - 2 (2 n_up - 1) (Theorem 12).  Circles: the first n_up with W_rev > a.
Exact formulas only.  Usage: python3 fig_constants.py [outfile.pdf]
"""
import sys, math
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

REV, FWD1, FWD2 = "#f47230", "#257de0", "#00b894"      # categorical slots 2, 1, 3 (validated)
INK, INK2 = "#191919", "#666666"
NS = list(range(1, 7))


def wrev(n):
    b, c = 3 * (n - 1), 2 * (2 * n - 1)
    return (b + math.sqrt(b * b + 4 * c)) / 2


def main(out):
    plt.rcParams.update({"font.size": 9, "font.family": "sans-serif", "font.sans-serif": ["Liberation Sans", "Arial", "Helvetica"], "mathtext.fontset": "custom", "mathtext.rm": "Liberation Sans", "mathtext.it": "Liberation Sans:italic", "mathtext.bf": "Liberation Sans:bold", "mathtext.cal": "Liberation Sans", "pdf.fonttype": 42, "axes.edgecolor": INK2,
                         "xtick.color": INK2, "ytick.color": INK2, "axes.labelcolor": INK})
    fig, ax = plt.subplots(figsize=(5.6, 3.5))
    series = [("$a$, single downstream cycle", FWD1, [n + 1 for n in NS], "o"),
              ("$a$, dual downstream cycle", FWD2, [2 * n + 3 for n in NS], "s"),
              (r"$W_{\mathrm{rev}}$, reversed upstream fluxes", REV, [wrev(n) for n in NS], "D")]
    for lab, col, ys, mk in series:
        ax.plot(NS, ys, "-", color=col, lw=2, marker=mk, ms=5, mec="white", mew=1, label=lab)
    w = [wrev(n) for n in NS]
    for nd, col in ((1, FWD1), (2, FWD2)):
        k = next(i for i, n in enumerate(NS) if w[i] > nd * (n + 2) - 1)
        ax.plot([NS[k]], [w[k]], "o", ms=14, mfc="none", mec=INK, mew=1.1)
        ax.annotate(f"$W_{{\\mathrm{{rev}}}} = {w[k]:.3f} > a = {nd * (NS[k] + 2) - 1}$", (NS[k], w[k]),
                    xytext=(14, -22) if nd == 1 else (-12, 12), textcoords="offset points",
                    ha="left" if nd == 1 else "right", fontsize=8, color=INK)
        print(f"n_down = {nd}: W_rev first exceeds a at n_up = {NS[k]} ({w[k]:.4f})")
    ax.set_xticks(NS); ax.set_xlabel(r"sites of the upstream cycle, $n_{\mathrm{up}}$")
    ax.set_ylabel(r"critical constant ($1/\lambda$)")
    ax.set_ylim(0, 17.5)
    ax.grid(axis="y", color="#e4e3df", lw=0.6); ax.set_axisbelow(True)
    for s in ("top", "right"): ax.spines[s].set_visible(False)
    ax.legend(frameon=False, fontsize=8, loc="upper left")
    fig.tight_layout(); fig.savefig(out); print("written", out)


if __name__ == "__main__":
    main(sys.argv[1] if len(sys.argv) > 1 else "fig_constants.pdf")
