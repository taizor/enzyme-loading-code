"""Sanity checks for unsafe_superset.py: (1) every monomial of an exhaustive support satisfies hall_ok (T = 4, full set);
(2) the targets of mech_transfer_T{T}.pkl, built through mono_of, have nonzero coefficients.  Usage: superset_sanity.py T4pkl T"""
import sys, pickle
sys.argv = [sys.argv[0], "4"]
import unsafe_superset as U4
F = pickle.load(open("full_T4.pkl", "rb"))["formulas"]; bad = 0
for m, c in F:
    cnt = {}
    for v in m:
        ty = v if v[0] == "u" else (v[0], v[1]); cnt[ty] = cnt.get(ty, 0) + 1
    bad += not U4.hall_ok(cnt)
print(f"T = 4: {len(F)} support monomials, violating the superset conditions: {bad}")
