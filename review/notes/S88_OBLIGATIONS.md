# The 11 REQUIRED-OPEN obligations of the S88 route, one by one (v2.27)

Theorem S88 (the class rising at L - 1) enters the closure of Theorem S151 through Proposition S81 and Theorems S84-S87
(the paper route) and through S71-S76 for the vertex and first-family parts. None of the 11 rows below is REPLACED: an
independent verifier covers only part of what each claims (instruction of v2.27: no automatic replacement).

| obligation | claim | independent coverage now | what is missing | decision |
|---|---|---|---|---|
| P103_verify | Prop S81, Thm S88: re-check of the 1,310 U-hull certificates | S88-UPARTS: (C1) at the cut L - 2 for 1,660 of 1,716 U parts; S88-KTERM/S88-KP (P105): all 1,178 K/P rows | 56 U parts: 24 first family ((C1) false, exact witnesses), 32 vertex type (16 certified in exploration only, 16 open in a, b, c >= 3) | REQUIRED-OPEN |
| P103_sym, P103_sym2 | Prop S81, U-hull certificates (passes 1, 2) | none for the hull route; the 1,660 parts above use a different bound (C1 by the 8 pieces of h_{L-2}) | the paper's route uses the sided bound (Lemma S68), which fails at even T for the 32 vertex parts (about 6 %, path [2, 1, 2, 1, 1, 1, 3, 8]); REVISION_MAP row 18 | REQUIRED-OPEN; the paper route needs repair or another bound |
| T93 | Thm S71 (compensation; identity for Q_0 symbolic; 3,000 sizes, 20,000 carrier words) | none | the symbolic identity is re-checkable from lib/h1 forms; the size and word checks are numeric in the paper | REQUIRED-OPEN; first candidate for v2.28 (identity part) |
| T95, T98 | Thms S73, S76 (identities with Q_{L-1}, Q_L, Q_{L+1}, T = 4..9; tau = 1, T = 4..12) | lib/h1 has the forms, including the extra last form of even T ('L+1') used by the S88 exploration | the identities over all T (the paper checks finite ranges) | REQUIRED-OPEN; v2.28 candidates (finite-range identities are quick; an every-T statement needs the parametrisation of lib/uparts) |
| T96 | Thm S74(a), every odd T, T = 5..13 | none | as T95 | REQUIRED-OPEN |
| T106 | Thm S84: first-family tails (204 direct, 16 by a generator, 20 open) | the 204 + 16 overlap with the 1,660 certified U parts, but the counting differs (tails vs U parts) and the map is not recorded | a tail-to-U-part map and the 20 open tails | REQUIRED-OPEN |
| T107 | Thm S85: 18 of the 20 open tails | none | compensation (S71) for the first family | REQUIRED-OPEN |
| P108 | Prop S86: second essential tail, 23 conditions | none | as T107 | REQUIRED-OPEN |
| P109 | Prop S87: the last pair of tails | none | as T107 | REQUIRED-OPEN |

Order proposed for v2.28: (1) the tail-to-U-part map (T106 overlap, cheap); (2) the identities of S71, S73, S74, S76 from
lib/h1 (T93, T95, T96, T98), first on the paper's finite ranges, then in the variables of lib/uparts; (3) the first family by
compensation (T107, P108, P109); (4) the 16 open vertex parts (asymptotic treatment of a, c -> infinity) or the repaired S81.


## v2.28: outcome

Theorem S88 now has an independent route (ROUTE S88 -> S88_route in deps/OVERRIDES.tsv; ledger analytic entry S88_route):
S88-UCERT (1,660 U parts), VX-* (the 32 vertex-type U parts, notes/VERTEX.md), S88-KP and S88-KTERM (the 1,178 K/P rows),
FF-* (the 240 first-family tails, 24 of them by compensation, notes/FIRSTFAM.md), S88-COVERAGE (3,792 nonzero products,
2,907 distinct tails, 1,716 U parts).

| obligation | v2.28 class | reason |
|---|---|---|
| P103_verify | INDEPENDENT | (C1) for all 1,476 U parts outside the first family: S88-UCERT + VX-CERT |
| P103_sym, P103_sym2 | INDEPENDENT | the Table S4 vertices of S81 (V1, V5, V8, V9, V10 and mirrors) are certified U parts (VX-S81) |
| T106 | INDEPENDENT | the 240 first-family tails: map and proof (FF-MAP, FF-CERT) |
| T93, T95, T96, T98 | UNUSED | Theorems S71, S73, S74, S76 are used only by S72, S75, S77, S78, S80, S85, S88, S89 (paper edges); with the new route of S88 none of them is in the closure of S151 (deps/closure.py). Not re-proved; the manuscript must either keep them as unverified remarks or drop them |
| T107, P108, P109 | UNUSED | Theorems S85, S86, S87: their only users in the closure were S86 and S88; the tails they settle are among the 240 first-family tails proved by FF-CERT. Their own hypotheses ((X), (E), the 23 conditions, the coefficient tests) are not re-checked |

REQUIRED-OPEN: 0.
