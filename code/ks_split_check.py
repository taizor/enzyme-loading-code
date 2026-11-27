"""Exact-structure numeric threshold = max(dead threshold, alive threshold), compared with the rule (Conjecture 51).
Usage: ks_split_check.py n0,n1,... [...]"""
import sys
from ks_rule import forms
import ks_dead_thr, ks_alive_thr
for arg in sys.argv[1:]:
    ns = [int(x) for x in arg.split(",")]; f = forms(ns)
    d, a = ks_dead_thr.thr(ns), ks_alive_thr.thr(ns); m = max(f)
    print(ns, f"dead {d:.4f} alive {a:.4f} -> {max(d, a):.4f}; rule {m:.4f} ({'OK' if abs(max(d, a) - m) < 1e-5 * m else 'MISMATCH'}); forms", [round(x, 3) for x in f], flush=True)
