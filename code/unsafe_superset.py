"""Size-free unsafe side WITHOUT enumerating the generic support.
For each mechanism (mech_transfer_T{T}.pkl: letter-rule target, coefficient c (W - K_w) at a rung vertex) take the rule
weights of casc_T6_unsafe_proof.groups (groups NG - 2i, all other species / free enzymes -NG).  A competitor is a monomial
of the support, other than the target, whose weight (each variable may take the weight of an unused target slot of its own
(kind, tier) or the 'other' weight) is >= w(target).
Superset of the support (necessary conditions for a nonzero universal formula, from the law/row block structure):
  * D = T + 2 variables counted with multiplicity; at most one free X per tier, each u at most once, complexes multiplicity <= 2;
  * interval Hall conditions: for 0 <= a <= b <= T-1,
       #species(tiers a..b) + #u_{K_s}(a <= s <= b) + [u_P] + [a = 0] u_E1  <=  b - a + 3,
    and the complementary count (everything outside, plus u_P / interface u's) <= D - (b - a + 1)  [same rows argument].
Branch and bound over (kind, tier, label-structure) occupancies lists all superset patterns with weight >= w(target);
each one other than the target is then computed exactly (casc_univ_se) and must be the zero polynomial.
Usage: python3 unsafe_superset.py T"""
import sys, pickle, itertools, time, symengine as se
T = int(sys.argv[1]); D = T + 2
from casc_univ import setup
from casc_univ_se import se_rows, coefficient_se
S = setup(T, ["P"] * T); R = se_rows(S)
MECH = pickle.load(open(f"mech_transfer_T{T}.pkl", "rb"))
def groups(word, tgt):
    lets = word.split(); di = lets.index("d") if "d" in lets else 0; tl = [x for x in lets if x != "d"]; bt = di
    sp_t = {}
    for v in tgt:
        if v[0] != "u": sp_t.setdefault(v[1], []).append(v)
    if bt == 0:
        return [[("X", 0, 1)], [("KX", 0, 1)] + sp_t[1]] + [sp_t[t] for t in range(2, T - 1)] + [[("KX", T - 1, 1)], [("PX", T - 1, 1)]]
    Xs = [v for v in sp_t[bt] if v[0] == "X"][0]; G = [[Xs, ("u", "E1")]]
    for t in range(bt + 1, T - 1): G.append(sp_t[t])
    if bt == T - 1: G.append([("PX", T - 1, 1)])
    else: G += [[("KX", T - 1, 1)], [("PX", T - 1, 1)]]
    lead = 0
    while lead + 1 < bt and tl[lead] == "f": lead += 1
    G.append([("PX", 0, 1)] + [v for t in range(1, lead + 1) for v in sp_t[t]])
    for t in range(lead + 1, bt): G.append(sp_t[t])
    return G
def tgt_of(M):
    out = []
    for k, l in M["E0"]: out.append(("u", "E1") if k == "u" else (k, 0, l))
    for t, k in enumerate(M["mids"], 1): out.append((k, t, 1))
    for k, l in M["EL"]: out.append((k, T - 1, l))
    return out
# item types: ('u', E) or (kind, tier); a 'unit' list entry = (type, label-structure) with multiplicity
UTYPES = [("u", E) for E in S["enz"]]
STYPES = [(k, t) for t in range(T) for k in ("X", "KX", "PX")]
def hall_ok(cnt):
    """cnt: dict type -> multiplicity count (with multiplicity)."""
    tot = sum(cnt.values())
    if tot != D: return False
    for a in range(T):
        for b in range(a, T):
            s = sum(cnt.get((k, t), 0) for t in range(a, b + 1) for k in ("X", "KX", "PX"))
            s += sum(cnt.get(("u", f"K{s_}"), 0) for s_ in range(max(a, 1), b + 1)) + cnt.get(("u", "P"), 0)
            if a == 0: s += cnt.get(("u", "E1"), 0)
            if s > b - a + 3: return False
            # complement: species outside [a, b], u_K outside, u_E1 if a > 0  must fit in the remaining D - (b - a + 1) rows
            # (rows F_s for s outside [a-1, b], e0 if a > 0, e1 and the interface F_{a-1}) -- implied by the total count
    return True
def search(M, word):
    tgt = tgt_of(M); G = groups(word, tgt); NG = len(G)
    spec = {v: NG - 2 * i for i, g in enumerate(G) for v in g}; other = -NG
    wT = sum(spec.values())
    slot = {}
    for v, w in spec.items(): slot[("u", v[1]) if v[0] == "u" else (v[0], v[1])] = w
    # options per type: list of (multiplicity units, weight, label-structure)
    opts = {}
    for ty in UTYPES + STYPES:
        ws = slot.get(ty, None); o = [(0, 0, ())]
        if ty[0] == "u" or ty[0] == "X":
            o.append((1, ws if ws is not None else other, ("1",)))
        else:
            for struct in [("1",), ("2",), ("1", "1"), ("2", "1"), ("1", "1", "1"), ("2", "2"), ("2", "1", "1")]:
                mult = sum(int(x) for x in struct)
                # best assignment: the slot (if any) to the label with the largest multiplicity when its weight is positive
                if ws is None: w = other * mult
                else:
                    big = max(int(x) for x in struct); w = max(ws * big + other * (mult - big), other * mult + (ws - other) * min(int(x) for x in struct))
                o.append((mult, w, struct))
        opts[ty] = o
    types = UTYPES + STYPES
    NEG = -10 ** 9
    BW = [[NEG] * (D + 1) for _ in range(len(types) + 1)]; BW[len(types)][0] = 0
    for i in range(len(types) - 1, -1, -1):
        for r in range(D + 1):
            best = NEG
            for m_, w_, _ in opts[types[i]]:
                if m_ <= r and BW[i + 1][r - m_] > NEG: best = max(best, w_ + BW[i + 1][r - m_])
            BW[i][r] = best
    found = []
    def rec(i, cnt, units, wt, choice):
        if units > D: return
        if i == len(types):
            if units == D and wt >= wT and hall_ok(cnt): found.append(dict(choice))
            return
        if BW[i][D - units] == NEG or wt + BW[i][D - units] < wT: return
        ty = types[i]
        for m_, w_, st in opts[ty]:
            if units + m_ > D: continue
            if m_: cnt[ty] = m_; choice[ty] = st
            rec(i + 1, cnt, units + m_, wt + w_, choice)
            if m_: del cnt[ty]; del choice[ty]
    rec(0, {}, 0, 0, {})
    return tgt, wT, NG, found
def mono_of(choice):
    mono = []
    for ty, st in choice.items():
        if ty[0] == "u": mono.append(ty); continue
        for lab, mult in enumerate(st, 1): mono += [(ty[0], ty[1], lab)] * int(mult)
    return tuple(mono)
if __name__ == "__main__":
    t0 = time.time()
    import os
    _part = os.environ.get("PART")
    items = list(MECH.items())
    if _part: k, K_ = map(int, _part.split("/")); items = [it for i, it in enumerate(items) if i % K_ == k]
    _skip = set(os.environ.get("SKIPW", "").split("|")) - {""}
    items = [it for it in items if it[0] not in _skip]
    for word, M in items:
        tgt, wT, NG, found = search(M, word)
        tkey = sorted(((v[0], v[1]) if v[0] != "u" else v for v in tgt), key=str)
        nonzero = []
        for ch in found:
            mono = mono_of(ch)
            if sorted(((v[0], v[1]) if v[0] != "u" else v for v in mono), key=str) == tkey and all(st == ("1",) for st in ch.values() if True): continue
            c = coefficient_se(S, R, mono)
            if c != 0: nonzero.append(mono)
        print(f"{word:18s} w(target) = {wT} (groups {NG}, other {-NG}); superset patterns with weight >= w(target): {len(found)} "
              f"(incl. target); nonzero competitors: {len(nonzero)} {nonzero[:2]} ({time.time()-t0:.0f}s)", flush=True)
