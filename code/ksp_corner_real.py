"""Realizability of the start corners (ksp_start_corners.py): every tier's placement is one of ksp_family.tier_options.
Usage: KS_PH=P,..,P ksp_corner_real.py T"""
import sys, ast, subprocess
T = int(sys.argv[1]); sys.argv = [sys.argv[0], str(T), "1", "1"]
import ksp_family as F
out = subprocess.run([sys.executable, "ksp_start_corners.py", str(T)], capture_output=True, text=True).stdout
bad = 0; nj = 0
for line in out.strip().split("\n"):
    spec, st, Q = line.split("\t"); st = ast.literal_eval(st); nj += 1
    byt = {}
    for h in st: byt.setdefault(F.tier_of(h), []).append(h)
    for t, hs in byt.items():
        if tuple(st[h] for h in hs) not in F.tier_options(t, hs): bad += 1; print("NOT REALIZABLE", spec, t, {h: st[h] for h in hs})
print(f"T = {T}: {nj} canonical corners, tiers not realizable: {bad}")
