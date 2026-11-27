"""Structure of the joint-sharing quadratics: Q = W^2 - bW - c = (W+1)^2 - beta (W+2) + delta, beta = b+2, delta = 2beta - c - 1.
Prints beta, delta factored for T = 2..5 (T = 2: Theorem 38, T = 3: Theorem 39(a))."""
import sympy as sp
def load_lines(T, lines):
    n = sp.symbols(f'n0:{T}'); W = sp.Symbol('W'); loc = {f'n{i}': n[i] for i in range(T)}; loc['W'] = W
    out = []
    for l in lines:
        p = sp.Poly(sp.sympify(l.replace('^', '**'), locals=loc), W); b = sp.expand(-p.coeff_monomial(W)); c = sp.expand(-p.coeff_monomial(1))
        out.append((sp.factor(b + 2), sp.factor(sp.expand(2 * (b + 2) - c - 1))))
    return out
T2 = ["W^2 - (n0*(n1+2)-2)*W - (2*n0*(n1+1)-1)"]
T3 = ["W^2-(n0*n1*n2+2*n0*n1+n0*n2+2*n0+n1*n2+n1-2)*W-(2*n0*n1*n2+2*n0*n1+2*n0*n2+2*n0+2*n1*n2+n1-1)",
      "W^2-(n0*n1*n2+2*n0*n1+2*n1*n2+2*n1-2)*W-(2*n0*n1*n2+2*n0*n1+4*n1*n2+2*n1-1)",
      "W^2-(n0*n1*n2+n0*n1+n0*n2+n0+2*n1*n2+n2-2)*W-(2*n0*n1*n2+n0*n1+2*n0*n2+n0+4*n1*n2+2*n2-1)"]
for T, lines in ((2, T2), (3, T3), (4, open('ksp_T4_all_Q5.txt').read().split('\n')), (5, open('ksp_T5_all_Q.txt').read().split('\n'))):
    print(f"T = {T}")
    for k, (be, de) in enumerate(load_lines(T, [l for l in lines if l.strip()])): print(f"  form {k}: beta = {be}\n           delta = {de}")
# comparison with the kinase-only forms (Conjecture 51 / Theorem 62): beta_i - (K_i + 1), K_i linear part (Kp for quadratic)
if __name__ == "__main__":
    import sys; sys.argv = [sys.argv[0], "2"]
    from ks_form_mono import forms_sym
    for T, lines in ((3, T3), (4, open('ksp_T4_all_Q5.txt').read().split('\n')), (5, open('ksp_T5_all_Q.txt').read().split('\n'))):
        n = sp.symbols(f'n0:{T}'); Fk = forms_sym(list(n)); BD = load_lines(T, [l for l in lines if l.strip()])
        print(f"T = {T}: beta_i - (K_i + 1)   [K-only kind]")
        for i in range(T):
            print(f"  tier {i}: {sp.factor(sp.expand(BD[i][0] - Fk[i][1] - 1))}   [{Fk[i][0]}]   delta = {BD[i][1]}")
