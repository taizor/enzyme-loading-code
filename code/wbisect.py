import sys
from gencert import cert, MODULES
name = sys.argv[1]; lo, hi = float(sys.argv[2]), float(sys.argv[3]); it = int(sys.argv[4])
conv = MODULES[name]
ok = lambda w: cert(conv, (), {f"{E}:{S}": w for E, S, _ in conv})[0] == 0
assert ok(hi), "upper weight not certified"
for _ in range(it):
    mid = (lo + hi) / 2
    if ok(mid): hi = mid
    else: lo = mid
    print(f"{name}: certified weight in ({lo:.5f}, {hi:.5f}]  ->  certificate loading bound lambda_c in [{1/hi:.5f}, {1/lo:.5f})", flush=True)
