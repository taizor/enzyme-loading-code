"""Turn a kshare_unsafe.py log into a mechanism file for kshare_mech_check.py (first target per form).
Usage: mkmech.py unsafe.log "S" "K1;K2;..." out.py"""
import sys, re, ast
log = open(sys.argv[1]).read().split("\n"); S = [int(c) for c in sys.argv[2]]; Ks = sys.argv[3].split(";"); mechs = []; k = -1; took = set()
for i, l in enumerate(log):
    if l.startswith("form "): k += 1
    elif l.strip().startswith("target") and k not in took:
        took.add(k); tgt = ast.literal_eval(l.split("target", 1)[1].strip())
        vx = log[i + 1].split("vertex", 1)[1].strip(); vx = {a: tuple(str(z) for z in b) for a, b in ast.literal_eval(re.sub(r"(n\d)", r"'\1'", vx)).items()}
        w = re.sub(r"np\.float64\(([-\d.]+)\)", r"\1", log[i + 2].split("weights", 1)[1].strip())
        wd = ast.literal_eval(w)[0]
        mechs.append({"K": Ks[k], "target": list(tgt), "vertex": vx, "weights": {a: int(b) for a, b in wd.items()}})
open(sys.argv[4], "w").write(repr({"S": S, "mechs": mechs}))
print(len(mechs), "mechanisms")
