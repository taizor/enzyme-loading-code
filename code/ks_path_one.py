"""Certify single paths (labels as printed by ks_dead_paths_flint.py) with chosen methods.
Usage: T=9 ks_path_one.py "L4 7:Q1 6:17 ... start:l" [...]  (env RADII, PART)"""
import os, sys
T = int(os.environ["T"]); sys.argv = ["x", str(T)]
src = open("ks_dead_paths_flint.py").read().split("t0 = time.time()")[0]
exec(src)
for arg in sys.argv[1:] if False else os.environ["PATHS"].split(";"):
    parts = arg.split(); end = parts[-1].split(":")[1]; lab = tuple(parts[:-1])
    path = (lab[0],) + tuple((int(x.split(":")[0]), x.split(":")[1]) for x in lab[1:])
    order = numeric_rank(path, end); res = None
    for rad in tuple(int(x) for x in os.environ.get("RADII", "1,2,3,4,5,6,7,8").split(",")):
        nums = rt_num(lab, end, rad)
        print("  radius", rad, "terms", [len(x.coeffs()) for x in nums], flush=True)
        r = [certify(cn, order) for cn in nums]
        if all(r): res = ("rtilde", rad, r); break
    print(arg, "->", res, flush=True)
