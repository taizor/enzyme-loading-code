"""Composite words of split tight chains with the R-type start (a -form of value N_eff - 1, written as a leading d):
   d . Pre . s . w_r   with split tier p in 1..T-2, Pre on tiers 1..p-1 from the -form start (empty, m Q, or m Q g with
   Q in (f|gm)*), split letter s = f0 after a -form and f after a +form, and w_r a word of the right path (tiers p..T-1)."""
from casc_grammar2 import seqs, words
def composites(T):
    out = set()
    for p in range(1, T - 1):
        k = p - 1; pres = []
        if k == 0: pres.append(((), "-"))
        else:
            for Q in seqs(k - 1, [("f",), ("g", "m")]): pres.append((("m",) + tuple(Q), "+"))
            if k >= 2:
                for Q in seqs(k - 2, [("f",), ("g", "m")]): pres.append((("m",) + tuple(Q) + ("g",), "-"))
        for pre, form in pres:
            s = ("f0",) if form == "-" else ("f",)
            for wr in words(T - p): out.add(("d",) + pre + s + tuple(wr))
    return sorted(out)
if __name__ == "__main__":
    for T in range(3, 9): print(T, len(composites(T)))
