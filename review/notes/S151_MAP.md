# Theorem S151: remaining proof map (v2.25)

Generated from `S151_MAP.tsv` (`python3 review/s151_map.py`, after `review/ledger.py`); an obligation counts as closed only
when INDEPENDENT_VERIFIED. v2.25 added Lemma S138 and the statements combined in the proof of Theorem S149 (S141-S148),
which were missing from the map (S149-CHAIN).

| component | obligation lines | independent | open |
|---|---|---|---|
| H1: sub-path monotonicity | 3 | 3 | - |
| H2: S88 | 2 | 1 | P103_verify |
| H2: S90-S92 | 7 | 7 | - |
| H2: S135 (words rising once at 1 <= j <= L - 3) | 30 | 30 | - |
| H2: S137, S139 | 7 | 7 | - |
| H2: S140, S149 | 16 | 1 | L163a, L163b, L165, P166, P167, L168_0, L168_a, P169a_0, P169a_1, P169b_0, P169b_1, P170, P170b, P170a |
| H2: S150 | 5 | 5 | - |

S149-CHAIN (logical check): Theorem S149 = S142 (T >= 3) and S148 (b) (T = 2) for words at level 1; a rise once at tier j:
S144, S145, S147 (a) with S146 for the KU/PU parts, S147 (b, c) with Step 3 of S139 for the KP part (P161_13, independent);
bounces by S98; T = 3 by S148 (a). The chain is complete as stated; its computational rows S141-S148 (14 ids) are still
RERUN_OUTPUT_ONLY.

Outside this map, needed obligations without independent evidence remain for the dependencies of S88 (S61-S87), S98
(S93-S97), the S101-S120 route of S135 and rows of the main paper (Lemma 8, Theorems 13-15, Section 7); OBLIGATIONS.tsv is
the source (48 of 115 needed obligations not independent after v2.25).
