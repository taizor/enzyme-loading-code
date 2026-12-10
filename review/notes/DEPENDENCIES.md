# Proof-dependency closure (v2.26, hardened in v2.27)

## v2.27 hardening (Priority A)
* Self-loops are cycles (an edge X -> X is refused).
* The ledger ids come only from outputs recorded by the last verifier run (out/RUN.json hashes); a stale or unrecorded
  output and a duplicate id are refused.
* REPLACED needs an audited record (deps/REPLACEMENTS.tsv) bound to notes/REPLACEMENTS.md by its SHA-256 and naming the
  obligation, its result and every replacing id in its own section. Kind SAME (another proof IMPLIES the result): the
  replacing ids must prove results with an independent route. Kind USES (the result is no longer used): every paper user of
  the result must have an independent route. The existence of an id is no longer enough (P103_verify -> S137-RULE refused).
  Limitation: the implication of a SAME record is checked by the audit of the note, not by the program.
* A ROUTE registers its own dependencies: the results it names (column b) and, as proved leaves, its ids and the premise ids
  of its obligations; cycles through routes are detected.
* PARTWISE needs part-level rows (deps/PARTS.tsv), which must stay within the pair and be acyclic.
* The Verification paragraph after Theorem S151 (who reviewed which hand inputs) is not part of the proof: its references are
  CONTEXT. The proof itself cites S47, S54, S58-S60, S88, S90-S92, S98, S135, S137, S139, S140, S149, S150.
* The 14 former replacements of v2.26 (old S135 route, L88, L123, L125) had no audit; they are now UNUSED (outside the
  closure), which is not counted as closed. The 3 replacements of S148 by S150 are audited (SAME).
* tests/test_deps.py: 18 damages, all refused.

Recount (unique ids): of the 33 non-independent rows outside the old S151 map, REQUIRED-OPEN 13 (S88 route 10: P103_sym,
P103_sym2, P108, P109, T93, T95, T96, T98, T106, T107; S95-S97: L117, P118, P119), INDEPENDENT 3, OUTSIDE-S151 3, UNUSED 14.
P103_verify was inside the old map (with the 6 rows of S144, S145, S147): REQUIRED-OPEN 7 there. Total REQUIRED-OPEN 20.


`deps/extract.py` reads the LaTeX of the paper and Online Resource 1 and lists every reference from the region of a numbered
result (statement and proof, up to the next result or section) to another result, ranges "A--B" expanded: `deps/EDGES.tsv`
(595 candidate edges, 178 results; source hashes in its first line). Every edge counts as a logical dependency unless
`deps/OVERRIDES.tsv` says otherwise, with a reason:

* CONTEXT a b: a remark, comparison, figure caption, outline or forward pointer ("below") that is not part of the proof of a;
* PARTWISE a b: acyclic at the level of parts (S143 uses only the recursion of Lemma S146 (a), (b));
* ROUTE r ids: r is established by an independent route; its paper edges are cut, every needed obligation of r must be
  independent and every premise of those obligations proved, every id must exist;
* REPLACED o ids: obligation o is replaced by existing ids (L88, L123, L125 and the 11 rows of the old S135 route).

`deps/closure.py` computes the closure of Theorem S151 and Theorem 25 and classifies all 115 needed obligations
(`deps/OBLIGATION_CLASSES.tsv`, `deps/PROOF_DEPENDENCIES.tsv`). It refuses (NOT CLOSED) on unknown results or obligations,
obligations without a statement, invalid routes or replacements, context overrides for missing edges, overrides without a
reason and cycles in the closure. `tests/test_deps.py`: 9 damages, all refused.

## Result (v2.26, after part 2: S141, S143, S146 closed; S148 replaced by S150)
* INDEPENDENT 75, REPLACED 17, OUTSIDE-S151 3, REQUIRED-OPEN 20: P166, P167, P169a_0, P169a_1, P169b_0, P169b_1 (S144, S145,
  S147), L117, P118, P119 (S95-S97), and the S88 route (11).

## Result (v2.26, part 1)
* STRUCTURE CLOSED: 117 results in the closure, no cycle after 54 documented overrides.
* Classes: INDEPENDENT 70, REPLACED 14, OUTSIDE-S151 3 (L6_split = Lemma 8, P13_faces = Theorems 13-15, S5_switch = Section 7:
  main-text results outside the closure of Theorems 25 and S151), REQUIRED-OPEN 28.
* REQUIRED-OPEN: S141-S148 (14), S95-S97 (L117, P118, P119: the bounce class; missing from the old S151 map), and the paper route
  of Theorem S88 (P103_verify, P103_sym, P103_sym2, P108, P109, T93, T95, T96, T98, T106, T107; the last ten become REPLACED once
  S88 has an independent route and Theorem S151 is combined by an independent chain).
* L83, L84, L94 (Lemmas S61, S62, S72) closed by verify_letters.py in v2.26.

Hand proofs of the paper (results without a computational obligation) are accepted as proofs; they are listed in
PROOF_DEPENDENCIES.tsv with route "paper".

## v2.27 final counts

After verify_extbound.py, verify_s145.py and verify_bounce.py: INDEPENDENT 84, REPLACED 3, OUTSIDE-S151 3, UNUSED 14,
REQUIRED-OPEN 11 (P103_verify, P103_sym, P103_sym2, T93, T95, T96, T98, T106, T107, P108, P109; notes/S88_OBLIGATIONS.md).

## v2.28 final counts

ROUTE S88 -> S88_route (notes/S88_OBLIGATIONS.md, section v2.28). INDEPENDENT 88, REPLACED 3, OUTSIDE-S151 3, UNUSED 21,
REQUIRED-OPEN 0. The 7 newly UNUSED rows (T93, T95, T96, T98, T107, P108, P109) belong to Theorems S71, S73, S74, S76, S85-S87,
which no result in the closure of Theorem S151 uses any more.
