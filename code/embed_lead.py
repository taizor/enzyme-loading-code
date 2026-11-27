"""Exact leading coefficient for shared-P pairs embedded in larger cascades (unsafe side of Theorem 3' corollary)."""
import sympy as sp_
from tropdet import lead_term

def run(name, conv, special, uexp, eq_release):
    sp = sorted({s for E, S, P in conv for s in (E, S, P, f"{E}:{S}")})
    wx = {s: -100 for s in sp}; wx.update(special)
    for E in {E for E, _, _ in conv}: wx[f"u_{E}"] = uexp.get(E, 0)
    wrate = {}
    for c, (E, S, P) in enumerate(conv):
        wrate[2 * c] = -100; wrate[2 * c + 1] = 100 if (E, S, P) == eq_release else -100
    D, top, detLP, r = lead_term(conv, tuple([1] * len(conv)), wx, wrate)
    print(f"{name}: leading order t^{top/100:+.2f}, coefficient {sp_.factor((-1) ** r * D / detLP)}", flush=True)

# MAPK with P1 = P2 (tier 1 single = upstream, tier 2 dual = downstream, tier 3 dual with its own P3): a = 5
conv = [("E1", "KKK", "KKKp"), ("P", "KKKp", "KKK"),
        ("KKKp", "KK", "KKp"), ("KKKp", "KKp", "KKpp"), ("P", "KKpp", "KKp"), ("P", "KKp", "KK"),
        ("KKpp", "K", "Kp"), ("KKpp", "Kp", "Kpp"), ("P3", "Kpp", "Kp"), ("P3", "Kp", "K")]
run("MAPK P1=P2", conv, {"P:KKKp": -27, "KK": 100, "KKpp": 0, "P:KKpp": 37},
    {"E1": 80, "P": -100, "KKKp": -90, "KKpp": 0, "P3": 0}, ("P", "KKKp", "KKK"))
# 4-tier cascade, P shared by tiers 3 and 4 (dual, dual): a = 7
conv = [("E0", "Z", "Zp"), ("F0", "Zp", "Z"),
        ("Zp", "KKK", "KKKp"), ("E2", "KKKp", "KKK"),
        ("KKKp", "KK", "KKp"), ("KKKp", "KKp", "KKpp"), ("P", "KKpp", "KKp"), ("P", "KKp", "KK"),
        ("KKpp", "K", "Kp"), ("KKpp", "Kp", "Kpp"), ("P", "Kpp", "Kp"), ("P", "Kp", "K")]
run("4-tier, P shared by tiers 3,4", conv, {"P:KKp": -27, "K": 100, "Kpp": 0, "P:Kpp": 37},
    {"E0": 0, "F0": 0, "Zp": 0, "E2": 0, "KKKp": 80, "P": -100, "KKpp": -90}, ("P", "KKp", "KK"))
# MAPK P2 = P3 with a branch: KKpp also drives a single cycle D (own phosphatase Q): NOT allowed by Thm 3' (K internal)
