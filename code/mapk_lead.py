"""Exact leading coefficient of (-1)^r e_r prod x along the MAPK (P2 = P3) family direction (mapk_family.py)."""
import sympy as sp_
from tropdet import lead_term
conv = [("E1", "KKK", "KKKp"), ("E2", "KKKp", "KKK"),
        ("KKKp", "KK", "KKp"), ("KKKp", "KKp", "KKpp"), ("P", "KKpp", "KKp"), ("P", "KKp", "KK"),
        ("KKpp", "K", "Kp"), ("KKpp", "Kp", "Kpp"), ("P", "Kpp", "Kp"), ("P", "Kp", "K")]
sp = sorted({s for E, S, P in conv for s in (E, S, P, f"{E}:{S}")})
wx = {s: -100 for s in sp}
wx.update({"P:KKp": -27, "K": 100, "Kpp": 0, "P:Kpp": 37, "KKK": -100})
wx.update({"u_E1": 0, "u_E2": 0, "u_KKKp": 80, "u_P": -100, "u_KKpp": -90})
wrate = {}
for c, (E, S, P) in enumerate(conv):
    wrate[2 * c] = -100
    wrate[2 * c + 1] = 100 if (E == "P" and S == "KKp" and P == "KK") else -100
sigma = tuple([1] * len(conv))
D, top, detLP, r = lead_term(conv, sigma, wx, wrate)
print(f"MAPK P2=P3 forward family: leading order t^{top/100:+.2f}; (-1)^r e_r prod x leading coefficient = {sp_.factor((-1)**r * D / detLP)}")
