"""Per-enzyme loading certificates: loading(E) <= 1/inv[E]. Symbolic in all rates, all flux-sign patterns."""
import sys, time, itertools
from collections import defaultdict
from poscheck import mono_mul
from combdet import core_det_terms
from enzymatic import build
def cert(conv, rung_of_conv, inv):
    crn, species = build(conv); terms, rank = core_det_terms(crn.nu_p, crn.nu_m)
    rr = []; [rr.extend([c, c]) for c in rung_of_conv]; nr = max(rung_of_conv) + 1
    enz = sorted({E for E, _, _ in conv}); cpl = {E: [s for s in species if s.startswith(E + ":")] for E in enz}
    bad = 0; tot = 0
    for sg in itertools.product([1, -1], repeat=nr):
        poly = defaultdict(int)
        for (ch, comp), coeff in terms.items():
            parts = [((), coeff)]
            for r, kind in ch:
                s = sg[rr[r]]; m = f"m{rr[r]}"
                alts = ([((f"b{r}", 1),), ((m, 1),)] if s > 0 else [((f"f{r}", 1),)]) if kind == "f" else ([((f"b{r}", 1),)] if s > 0 else [((f"f{r}", 1),), ((m, 1),)])
                parts = [(mono_mul(pm, a), pc) for pm, pc in parts for a in alts]
            xalts = [()]
            for s_ in comp:
                nm = species[s_]
                alts = ([((f"u_{nm}", 1),)] + [((c, 1),) for c in cpl[nm]] * inv.get(nm, 1)) if nm in cpl else [((nm, 1),)]
                xalts = [mono_mul(xm, a) for xm in xalts for a in alts]
            for pm, pc in parts:
                for xm in xalts: poly[mono_mul(pm, xm)] += pc
        bad += sum(1 for v in poly.values() if (-1) ** rank * v < 0); tot += len(poly)
    return bad, tot, len(terms)
NETS = {
 "sharedP_par":   ([("E1","A","Ap"),("P","Ap","A"),("E2","B","Bp"),("P","Bp","B")], [0,0,1,1]),
 "sharedP_chain3":([("E1","A","Ap"),("P","Ap","A"),("Ap","B","Bp"),("P","Bp","B"),("Bp","C","Cp"),("P","Cp","C")], [0,0,1,1,2,2]),
 "sharedK_cross": ([("K","A","Ap"),("F1","Ap","A"),("Ap","B","Bp"),("K","B","Bp"),("F2","Bp","B")], [0,0,1,1,1]),
 "sharedP_skip":  ([("E1","A","Ap"),("P","Ap","A"),("Ap","B","Bp"),("F2","Bp","B"),("Bp","C","Cp"),("P","Cp","C")], [0,0,1,1,2,2]),
}
if __name__ == "__main__":
    name = sys.argv[1]; enzE = sys.argv[2]
    for v in [int(a) for a in sys.argv[3:]]:
        t0 = time.time(); bad, tot, nt = cert(*NETS[name], {enzE: v})
        print(f"{name}: loading({enzE}) <= 1/{v}, others <= 1: {'CERTIFIED' if bad == 0 else f'{bad} wrong-signed'} of {tot} monomials ({time.time()-t0:.0f}s)", flush=True)
