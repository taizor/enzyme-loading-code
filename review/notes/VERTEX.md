# The 32 vertex-type U parts (v2.28): (C1) by the exact chain decomposition

Verifier `verifiers/verify_vertex.py` (about 1 min), library `lib/vertex.py`, certificates `certificates/vertex_cert.json.gz`
(search: `explore/v228/vertex_cert.py`, LP only as a search, every certificate checked exactly), negative tests
`tests/test_vertex.py`. Ledger ids VX-TABLE, VX-CHAIN, VX-SLICES, VX-CERT, VX-S81 (VX-CROSS is numeric, not counted).

## Why the earlier attempts failed

The v2.23-v2.25 chain bound bounded every stop letter by the sided bounds of h_{tau-1}. At the stop on tier L - 2 this
includes letters acting on the smaller side of h_{L-3}, where the sided bound (beta - (x - z)) is loose; but the decisive
point is that at even T the binding constraint is the extra last form Q_{L+1} of Theorem 25, which the region at the cut L - 3 cannot
express (it needs n_1 separately). The inequality is asymptotically tight (a, c -> infinity), so no relaxation of these two
points can be certified; this was the open subdomain a, b, c >= 3.

## The argument

1. h_t(d) = max over the letters l of tier t of d.v_l + |g_l| h_{t-1}(sign(g_l) d) (Lemma S64; every letter maps the U ratio
   by y -> g y + v, checked on the database), h_0 from the nine first-letter points.
2. Chain decomposition: take the top letter that is not a chain carrier (ratio -(n + 1)); it sits on a tier tau, the
   chain carriers above it carry its value up. So h_{L-2}(d) <= max over tau of C_tau, with the stop letter bounded by
   PREM-SIDED (larger side exact, smaller side <= (X - 1) M + (Z + 1) m), or by the exact h_0 at tau = 1, or by the
   first-letter points at tau = 0. Pruning drops only letters dominated by a letter of the same ratio.
3. At tau = L - 2, an option on the smaller side with ratio |g| <= n is at most the chain carrier on the same side (g < 0)
   or on the larger side (g > 0) as soon as (n + 1 - |g|) S >= d.v - d.v_flip; the smaller side S of h_{L-3} is at least
   the value of the constant letters C1:01/00 or FC:00/01 of tier L - 3, (n + 1) M + n m >= 2 M + m. Words of that kind
   are covered by the stops tau < L - 2. Each such option may be certified either with its sided bound or by this comparison; in the final certificates all
   2,976 inequalities use the sided bound, so the comparison is not needed (the decisive change is point 4).
4. At even T the stop on L - 2 is evaluated in the slice tau = 1 of lib/deadparts (n_1 explicit), where the extra last
   form 'L+1' is available; the slice bounds E_even(2..T) >= 5, E_odd(2..T) >= 2 and the form itself are verified
   (symbolic derivation from the concatenation rule of lib/h1, and 60 explicit paths).
5. Every inequality s_f - C_tau >= 0 (stops L - 2, 0, 1..T; both parities of T and of tau; slices tau = 1, tau >= 3 for
   odd tau at even T) is certified by nonnegative rational multipliers of the constraints valid for W >= W* (Theorem 25
   forms, Q_tau, z >= beta_tau, the extra form at even T). All 32 parts pass on the base domain: 2,976 inequalities.

## Consequences

* (C1) holds for all 1,476 U parts outside the first family: 1,444 by S88-UCERT and 32 here.
* The hull vertices of Table S4 that are U parts of the class (V1, V4, V5, V7, V8, V9, V10 and mirrors) are among the
  1,660 certified U parts (VX-S81): Propositions S80 (V4, V7) and S81 hold for them independently. The paper's proof of
  S81 through the sided bound of Lemma S68 alone is not sufficient at even T (research/S88_RESIDUE.json, permanent
  regression example [2, 1, 2, 1, 1, 1, 3, 8]); the failure is in the bound, not in (C1): the exact chain decomposition
  above repairs it.
* V2, V3, V6 involve x = A_L (a path quantity) and are canonical tails of the second and third families; they are not
  U parts of the database class and are not needed by the new route of Theorem S88.
