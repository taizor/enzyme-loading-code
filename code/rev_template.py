"""Hand-derived template of the reduced reversed matrix (rows A1..An, B1..Bm, K:B_{m-1}, P:B_m; cols A1..An, B0..Bm,
P:B_m) versus the actual Schur-reduced matrix; plus the template determinant for many sizes."""
import sympy as sp_, sys
exec(open("reduce_rev.py").read().split("nu, nd = int")[0])
b1, b2 = sp_.symbols("b1 b2")

def template(n, m):
    A = [f"A{i}" for i in range(n + 1)]; B = [f"B{j}" for j in range(m + 1)]; K = A[n]
    cols = A[1:] + B + [f"P:B{m}"]; rows = A[1:] + B[1:] + [f"{K}:B{m-1}", f"P:B{m}"]
    c = {s: i for i, s in enumerate(cols)}; M = sp_.zeros(len(rows), len(cols))
    def put(r, s, v):
        if s in c: M[rows.index(r), c[s]] += v
    for i in range(1, n):
        put(A[i], A[i - 1], 1); put(A[i], A[i], -2); put(A[i], A[i + 1], 1)
    put(K, A[n - 1], 1); put(K, K, -(2 + b1)); put(K, B[m - 1], -1); put(K, B[m], -b1)
    for j in range(1, m - 1):
        put(B[j], B[j - 1], 1); put(B[j], B[j], -2); put(B[j], B[j + 1], 1)
    if m >= 2:
        put(B[m - 1], B[m - 2], 1); put(B[m - 1], B[m - 1], -(2 + b2)); put(B[m - 1], f"P:B{m}", 1 + b2)
    put(B[m], K, -b1); put(B[m], B[m], -(1 + b1))
    kb = f"{K}:B{m-1}"; put(kb, K, 1 + b1); put(kb, B[m - 1], 1); put(kb, B[m], b1)
    pb = f"P:B{m}"; put(pb, B[m - 1], b2); put(pb, B[m], 1); put(pb, pb, -(1 + b2))
    return M, rows, cols

ok = True
for n in range(1, 5):
    for m in range(1, 5):
        Mr, rn, cn, sign, det0 = reduced(n, m)
        T, rows, cols = template(n, m)
        # align the template to the reduced matrix's row/col order
        Ta = sp_.Matrix([[T[rows.index(r), cols.index(cc)] for cc in cn] for r in rn])
        same = (Ta - Mr).applyfunc(sp_.expand) == sp_.zeros(*Mr.shape)
        dT = sp_.factor(Ta.det())
        print(f"(n,m)=({n},{m}): template == reduced: {same};  elimination sign {sign} (pred (-1)^(m+1) = {(-1)**(m+1)});"
              f"  det = {dT} (pred (-1)^(n+1)(1+b1)(1+b2));  total = {sp_.factor(sign*dT)} vs det E[:,N] = {det0}", flush=True)
        ok &= same and sign == (-1) ** (m + 1) and sp_.expand(sign * dT - det0) == 0
print("ALL CONSISTENT" if ok else "MISMATCH")
for n, m in [(6, 6), (8, 3), (3, 9)]:
    T, rows, cols = template(n, m)
    print(f"template det ({n},{m}) =", sp_.factor(T.det()))
