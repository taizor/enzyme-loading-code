"""Symbolic proof check of the rung recursion: tangent equations f(nu+.z) - b(nu-.z) = omega for the four reactions of a
rung, with z_E = th, z_F = th - d, z_S = -th + s d + u0, z_C = p d + u0, z_C' = q d + u0, f_k = b_k + j."""
import sympy as sp_
th, d, u0, si, j, om = sp_.symbols("theta delta u0 s_i j omega")
b1, b2, b3, b4 = sp_.symbols("b1:5", positive=True)
p, q, s1 = sp_.symbols("p q s_ip1")
f = [bk + j for bk in (b1, b2, b3, b4)]; b = [b1, b2, b3, b4]
zE, zF = th, th - d
zSi, zSj = -th + si * d + u0, -th + s1 * d + u0
zC, zCp = p * d + u0, q * d + u0
eqs = [f[0] * (zE + zSi) - b[0] * zC, f[1] * zC - b[1] * (zE + zSj), f[2] * (zF + zSj) - b[2] * zCp, f[3] * zCp - b[3] * (zF + zSi)]
w = sp_.Symbol("w")       # omega = j*u0 + w*delta
sol = sp_.solve([sp_.expand(e - (j * u0 + w * d)).coeff(d) for e in eqs] , [p, q, s1, w], dict=True)[0]
rest = [sp_.simplify(sp_.expand(e - (j * u0 + w * d)).subs(sol).subs(d, 0)) for e in eqs]
G = [fk / bk for fk, bk in zip(f, b)]; GE, GF = G[0] * G[1], G[2] * G[3]; D = GE * GF - 1; c = (GF - 1) / D
print("theta and u0 parts vanish identically:", rest)
print("Delta  matches (G_E-1)(G_F-1)/(G_E G_F-1):", sp_.simplify(sol[s1] - si - (GE - 1) * (GF - 1) / D) == 0)
print("p - s_i matches (G1-1)c:", sp_.simplify(sol[p] - si - (G[0] - 1) * c) == 0)
print("q - s_i matches G3(G_E c - 1) - c:", sp_.simplify(sol[q] - si - (G[2] * (GE * c - 1) - c)) == 0)
