"""Weighted loading certificates: [E]_free >= sum_C w_C [C]  (integer weights per complex)."""
import sys, time, itertools
from collections import defaultdict
from poscheck import mono_mul
from combdet import core_det_terms
from enzymatic import build
from percert import NETS
NETS["sharedP1"] = ([("E1","A","Ap"),("P","Ap","A"),("Ap","B","Bp"),("P","Bp","B")], [0,0,1,1])
NETS["sharedP_dual"] = ([("E1","A","Ap"),("P","Ap","A"),("Ap","B","Bp"),("Ap","Bp","Bpp"),("P","Bpp","Bp"),("P","Bp","B")], [0,0,1,2,2,1])
def cert(conv, rung_of_conv, w):
    crn, species = build(conv); terms, rank = core_det_terms(crn.nu_p, crn.nu_m)
    rr = []; [rr.extend([c, c]) for c in rung_of_conv]; nr = max(rung_of_conv) + 1
    enz = sorted({E for E, _, _ in conv}); cpl = {E: [s for s in species if s.startswith(E + ":")] for E in enz}
    bad = 0
    for sg in itertools.product([1, -1], repeat=nr):
        poly = defaultdict(int)
        for (ch, comp), coeff in terms.items():
            parts = [((), coeff)]
            for r, kind in ch:
                s = sg[rr[r]]; m = f"m{rr[r]}"
                alts = ([((f"b{r}", 1),), ((m, 1),)] if s > 0 else [((f"f{r}", 1),)]) if kind == "f" else ([((f"b{r}", 1),)] if s > 0 else [((f"f{r}", 1),), ((m, 1),)])
                parts = [(mono_mul(pm, a), pc) for pm, pc in parts for a in alts]
            xalts = [((), 1)]
            for s_ in comp:
                nm = species[s_]
                alts = ([(((f"u_{nm}", 1),), 1)] + [(((c, 1),), w.get(c, 1)) for c in cpl[nm]]) if nm in cpl else [(((nm, 1),), 1)]
                xalts = [(mono_mul(xm, a), xc * ac) for xm, xc in xalts for a, ac in alts]
            for pm, pc in parts:
                for xm, xc in xalts: poly[mono_mul(pm, xm)] += pc * xc
        bad += sum(1 for v in poly.values() if (-1) ** rank * v < 0)
    return bad
if __name__ == "__main__":
    name = sys.argv[1]
    for spec in sys.argv[2:]:
        w = {kv.split("=")[0]: int(kv.split("=")[1]) for kv in spec.split(",")}
        t0 = time.time(); bad = cert(*NETS[name], w)
        print(f"{name}  weights {w}: {'CERTIFIED' if bad == 0 else f'{bad} wrong-signed'} ({time.time()-t0:.0f}s)", flush=True)
