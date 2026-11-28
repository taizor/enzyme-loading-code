"""Fig. 4: the threshold law of Theorem 18 for one phosphatase shared by an n_up-site and an n_down-site cycle.

Each cell shows 1/lambda* = max(a, W_rr), with a = n_down (n_up + 2) - 1 (forward mechanism) and W_rr the largest
root of c_rr(W) = W^2 - B' W - C' (doubly reversed mechanism), B' = n_up n_down - n_down + 2 n_up - 2,
C' = 2 n_up n_down - n_down + 2 n_up - 1.  The colour and the hatching say which mechanism sets the threshold; the line is the
crossover 2 n_up = 3 n_down of Theorem 18.  Exact formulas only; no fitted data.
Usage: python3 fig_threshold_map.py [outfile.pdf]
"""
import sys, math
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.lines
from matplotlib.patches import Rectangle, Patch

FWD, RR = "#257de0", "#f47230"          # categorical slots 1 and 2 (validated)
INK, INK2, SURF = "#191919", "#666666", "#ffffff"
N = 6


def a_of(nu, nd):
    return nd * (nu + 2) - 1


def wrr_of(nu, nd):
    B = nu * nd - nd + 2 * nu - 2
    C = 2 * nu * nd - nd + 2 * nu - 1
    return (B + math.sqrt(B * B + 4 * C)) / 2


def tint(hexcol, f):
    r, g, b = (int(hexcol[i:i + 2], 16) for i in (1, 3, 5))
    return '#%02x%02x%02x' % tuple(round(255 - f * (255 - c)) for c in (r, g, b))


def main(out):
    plt.rcParams.update({"font.size": 9, "font.family": "sans-serif", "font.sans-serif": ["Liberation Sans", "Arial", "Helvetica"], "mathtext.fontset": "custom", "mathtext.rm": "Liberation Sans", "mathtext.it": "Liberation Sans:italic", "mathtext.bf": "Liberation Sans:bold", "mathtext.cal": "Liberation Sans", "pdf.fonttype": 42, "axes.edgecolor": INK2,
                         "xtick.color": INK2, "ytick.color": INK2, "axes.labelcolor": INK})
    fig, ax = plt.subplots(figsize=(4.6, 4.6))
    gap = 0.04
    for nu in range(1, N + 1):
        for nd in range(1, N + 1):
            a, w = a_of(nu, nd), wrr_of(nu, nd)
            rr = w > a
            assert rr == (2 * nu >= 3 * nd)          # crossover of Theorem 18
            col = RR if rr else FWD
            ax.add_patch(Rectangle((nu - 0.5 + gap, nd - 0.5 + gap), 1 - 2 * gap, 1 - 2 * gap,
                                   facecolor=tint(col, 0.35), edgecolor=col, lw=1.0, hatch="////" if rr else None))
            txt = f"{a}" if not rr else f"{w:.2f}"
            ax.text(nu, nd, txt, ha="center", va="center", color=INK, fontsize=8.5,
                    bbox=dict(boxstyle="round,pad=0.15", fc="white", ec="none") if rr else None)
    isrr = lambda nu, nd: 1 <= nu <= N and 1 <= nd <= N and 2 * nu >= 3 * nd
    for nu in range(1, N + 1):                       # crossover drawn along the cell edges
        for nd in range(1, N + 1):
            if isrr(nu, nd) != isrr(nu - 1, nd) and nu > 1:
                ax.plot([nu - .5, nu - .5], [nd - .5, nd + .5], color=INK, lw=1.6, solid_capstyle="butt")
            if isrr(nu, nd) != isrr(nu, nd + 1) and nd < N:
                ax.plot([nu - .5, nu + .5], [nd + .5, nd + .5], color=INK, lw=1.6, solid_capstyle="butt")
    ax.set_xlim(0.5, N + 0.5); ax.set_ylim(0.5, N + 0.5)
    ax.set_xticks(range(1, N + 1)); ax.set_yticks(range(1, N + 1))
    ax.set_xlabel(r"sites of the upstream cycle, $n_{\mathrm{up}}$")
    ax.set_ylabel(r"sites of the downstream cycle, $n_{\mathrm{down}}$")
    ax.set_aspect("equal")
    for s in ("top", "right"): ax.spines[s].set_visible(False)
    ax.tick_params(length=0)
    ax.legend(handles=[Patch(facecolor=tint(FWD, .35), edgecolor=FWD, label=r"forward: $a=n_{\mathrm{down}}(n_{\mathrm{up}}+2)-1$"),
                       Patch(facecolor=tint(RR, .35), edgecolor=RR, hatch="////", label=r"doubly reversed: $W_{\mathrm{rr}}$, largest root of $c_{\mathrm{rr}}$"),
                       matplotlib.lines.Line2D([], [], color=INK, lw=1.6, label=r"crossover $2n_{\mathrm{up}}=3n_{\mathrm{down}}$")],
              loc="lower center", bbox_to_anchor=(0.5, 1.0), ncol=1, frameon=False, fontsize=8)
    fig.tight_layout()
    fig.savefig(out)
    print("written", out)


if __name__ == "__main__":
    main(sys.argv[1] if len(sys.argv) > 1 else "fig_threshold_map.pdf")
