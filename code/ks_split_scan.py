"""Scan Conjecture 51 with the dead/alive split (fast, numeric): sizes with skew (each n from 1..4 or, with prob. 1/3, 5..30).
Usage: ks_split_scan.py T count seed"""
import sys, random
from ks_rule import forms
import ks_dead_thr, ks_alive_thr
T, CNT, SEED = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); random.seed(SEED); bad = 0; dom = {"dead": 0, "alive": 0, "both": 0}
for _ in range(CNT):
    ns = [random.randint(5, 30) if random.random() < 1 / 3 else random.randint(1, 4) for _ in range(T)]
    f = forms(ns); m = max(f); d, a = ks_dead_thr.thr(ns), ks_alive_thr.thr(ns); x = max(d, a)
    ok = abs(x - m) < 1e-5 * m; bad += not ok
    dom["both" if abs(d - a) < 1e-5 * m else ("dead" if d > a else "alive")] += 1
    if not ok: print("MISMATCH", ns, d, a, f, flush=True)
print(f"T = {T}: {CNT} sizes, mismatches {bad}; decided by {dom}", flush=True)
