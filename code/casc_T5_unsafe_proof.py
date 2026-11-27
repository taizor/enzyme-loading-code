"""Size-free unsafe sides for the 5-tier single-phosphatase cascade (one P on all five tiers).
Each mechanism: rung-vertex kinds per tier, integer Newton weights (target species -> weight, all others 'other'),
expected coefficient.  prove() checks coef(target) / expected is a positive constant and that the target is the unique
maximiser of the weight over the generic support (all universal patterns, any sizes)."""
import sys, sympy as sp
from casc_unsafe_proof import prove, W
n = sp.symbols("n0:5", positive=True); n0, n1, n2, n3, n4 = n
P = lambda s: sp.sympify(s, locals={f"n{i}": n[i] for i in range(5)})
K = {"D": P("(n4+1)*(n0*(n1+1)*(n2+1)*(n3+1) + n1*(n2+1)*(n3+1) - n2*(n3+1) + n3 - 1)"),
     "12859": P("n0*n1*n2*n3*n4 + n0*n1*n2*n3 + n0*n1*n2*n4 + n0*n1*n2 + n0*n1*n3*n4 + n0*n1*n3 + n0*n1*n4 + n0*n1 + 2*n1*n2*n3*n4 + 2*n1*n2*n3 + 2*n1*n2*n4 + 2*n1*n2 + 2*n1*n3*n4 + 2*n1*n3 + 2*n1*n4 + 2*n1 - n2*n3*n4 - n2*n3 - n2*n4 - n2 + n3*n4 + n3 - n4 - 1"),
     "13238": P("n0*n1*n2*n3*n4 + n0*n1*n2*n3 + n0*n1*n3*n4 + n0*n1*n3 + n0*n2*n3*n4 + n0*n2*n3 + n0*n3*n4 + n0*n3 + 2*n1*n2*n3*n4 + 2*n1*n2*n3 + 2*n1*n3*n4 + 2*n1*n3 + 2*n3*n4 + 2*n3 - n4 - 1"),
     "13531": P("n0*n1*n2*n3*n4 + n0*n1*n2*n3 + n0*n1*n2*n4 + n0*n1*n2 + 2*n1*n2*n3*n4 + 2*n1*n2*n3 + 2*n1*n2*n4 + 2*n1*n2 + 2*n2*n3*n4 + 2*n2*n3 + 2*n2*n4 + 2*n2 + n3*n4 + n3 - n4 - 1"),
     "13171": P("n0*n1*n2*n3*n4 + n0*n1*n2*n3 + n0*n1*n2*n4 + n0*n1*n2 + n0*n2*n3*n4 + n0*n2*n3 + n0*n2*n4 + n0*n2 + 2*n1*n2*n3*n4 + 2*n1*n2*n3 + 2*n1*n2*n4 + 2*n1*n2 + n3*n4 + n3 - n4 - 1"),
     "13631": P("n0*n1*n2*n3*n4 + n0*n1*n2*n4 + n0*n1*n3*n4 + n0*n1*n4 + 2*n1*n2*n3*n4 + 2*n1*n2*n4 + 2*n1*n3*n4 + 2*n1*n4 + 2*n2*n3*n4 + 2*n2*n4 + 2*n4 - 1"),
     "K8": P("(n4+1)*(n3*((n0+2)*n1*(n2+1)+2*n2)-1)"),
     "13251": P("n0*n1*n2*n3*n4 + n0*n1*n2*n4 + n0*n1*n3*n4 + n0*n1*n4 + n0*n2*n3*n4 + n0*n2*n4 + n0*n3*n4 + n0*n4 + 2*n1*n2*n3*n4 + 2*n1*n2*n4 + 2*n1*n3*n4 + 2*n1*n4 + 2*n3*n4 - 1")}
A = ("F10m1", "B0m2", "B0m2", "B0m2", "F11m1")
M5 = {"D": (A, {("X", 0, 0): 3, ("KX", 0, 0): 2, ("KX", 1, 0): 2, ("KX", 2, 0): 1, ("KX", 3, 0): 0, ("KX", 4, "top"): -1, ("PX", 4, 0): -2}, -3, (W + 1) * (W - K["D"])),
      "12859": (A, {("u", "E1"): 3, ("X", 1, 0): 3, ("KX", 2, 0): 2, ("KX", 3, 0): 1, ("KX", 4, "top"): 0, ("PX", 4, 0): -1, ("PX", 0, 0): -2}, -3, W - K["12859"]),
      "13238": (A, {("u", "E1"): 3, ("X", 3, 0): 3, ("KX", 4, "top"): 2, ("PX", 4, 0): 1, ("PX", 0, 0): 0, ("KX", 1, 0): -1, ("KX", 2, 0): -2}, -3, W - K["13238"]),
      "13171": (A, {("u", "E1"): 3, ("X", 2, 0): 3, ("KX", 3, 0): 2, ("KX", 4, "top"): 1, ("PX", 4, 0): 0, ("PX", 0, 0): -1, ("KX", 1, 0): -2}, -3, W - K["13171"]),
      "13531": (("F10m1", "F10m1", "F10m1", "B0m2", "F11m1"), {("u", "E1"): 5, ("X", 2, 0): 5, ("KX", 3, 0): 3, ("KX", 4, "top"): 1, ("PX", 4, 0): -1, ("PX", 0, 0): -3, ("PX", 1, 0): -3}, -5, W - K["13531"]),
      "13631": (("F10m1", "F10m1", "B0m2", "B0m2", "F100"), {("u", "E1"): 5, ("X", 4, 0): 5, ("PX", 4, "top"): 3, ("PX", 0, 0): 1, ("PX", 1, 0): 1, ("KX", 2, 0): -1, ("KX", 3, 0): -3}, -5, W - K["13631"]),
      "K8": (("F10m1", "F10m1", "B0m2", "F10m1", "F11m1"), {("u", "E1"): 5, ("X", 3, 0): 5, ("KX", 4, "top"): 3, ("PX", 4, 0): 1, ("PX", 0, 0): -1, ("PX", 1, 0): -1, ("KX", 2, 0): -3}, -5, W - K["K8"]),
      "13251": (A, {("u", "E1"): 3, ("X", 4, "N"): 3, ("PX", 4, 0): 2, ("PX", 0, 0): 1, ("KX", 1, 0): 0, ("KX", 2, 0): -1, ("KX", 3, 0): -2}, -3, W - K["13251"])}
if __name__ == "__main__":
    which = sys.argv[1].split(",") if len(sys.argv) > 1 else list(M5)
    print("== one phosphatase on five tiers"); prove("casc_T5_PPPPP.pkl", {k: M5[k] for k in which}, n)
