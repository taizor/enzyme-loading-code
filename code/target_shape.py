"""Check the shape of every target (T=4..10): exactly one X tier p; u_E1 present iff p>0 (else KX_0 with X_0);
tiers right of p: KX only, plus PX at the last tier; tiers left of p: one KX or PX each."""
import pickle, collections
from sympy import Symbol
shapes = collections.Counter(); bad = 0
for T in range(4, 11):
    MECH = pickle.load(open(f"mech_transfer_T{T}.pkl", "rb"))
    for w, M in MECH.items():
        tg = [("u",) if k == "u" else (k, 0) for k, l in M["E0"]] + [(k, t) for t, k in enumerate(M["mids"], 1)] + [(k, T - 1) for k, l in M["EL"]]
        xs = [v[1] for v in tg if v[0] == "X"]
        ok = len(xs) == 1; p = xs[0] if ok else None
        if ok:
            byt = collections.defaultdict(list)
            for v in tg:
                if v[0] != "u": byt[v[1]].append(v[0])
            ok &= (("u",) in tg) == (p > 0)
            for t in range(T):
                L = sorted(byt[t])
                if t == p: exp_ok = L in (["X"], ["KX", "X"] if p == 0 else None, ["PX", "X"] if p == T - 1 else None)
                elif t == T - 1: exp_ok = L == ["KX", "PX"]
                elif t > p: exp_ok = L == ["KX"]
                else: exp_ok = L in (["KX"], ["PX"])
                if p == 0 and t == 0: exp_ok = L == ["KX", "X"]
                ok &= bool(exp_ok)
        shapes[(T, ok)] += 1
        if not ok: bad += 1; print("BAD", T, w, tg)
print(dict(shapes), "bad", bad)
