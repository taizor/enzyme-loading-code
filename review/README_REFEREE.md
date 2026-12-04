# For referees: what to run, and what each check depends on

The archive holds every script written during the research (`code/`, about 35,000 lines of Python) and the logs
of the original runs. A referee does not need to read or trust all of it. This folder gives

1. a **map** of which files each check actually uses (`PROOF_MAP.tsv`) and the role of every file (`FILES.tsv`);
2. **short runs** of the checks behind the main text (`verify.py --smoke`, `--main`);
3. **independent verifiers** (`verifiers/`): small programs that check stored certificates (`certificates/`, and
   the tables in `../data/`) in exact arithmetic, without any code of `code/`, together with negative tests
   (`tests/`) showing that damaged certificates are rejected.

Nothing here replaces or changes the proofs: the full archive and `../reproduce.py` remain the complete record.

## The map

`python3 review/proof_map.py` rebuilds both tables from the code. A file *uses* another when its code (comments
and docstrings excluded) imports it or names it; a check uses the files of its command, what they use, and the
files of the checks it needs. This over-approximates (a name that is never opened still counts).

| Role (`FILES.tsv`) | Files | Python lines | Meaning |
| --- | --- | --- | --- |
| proof | 173 | 10,800 | used by at least one exact check of `checks.tsv` (or by a build step that feeds one) |
| numerical | 45 | 2,300 | used only by numerical cross-checks and the figures; no proof depends on them |
| test | 2 | | driver tests |
| archived | 338 | 17,800 | named for a result in `SECTIONS.md`/`CHECKS.md`; used during the research, no check of its own |
| exploration | 110 | 3,500 | neither used by a check nor named for a result: search and diagnostic scripts |

Each of the 119 exact checks uses a median of about 600 and at most about 1,300 lines of Python
(`PROOF_MAP.tsv`, column `python_lines`), so a referee who wants to audit one result reads that closure, not the
archive. The column `builds` lists the build steps a check needs (detected from the files it reads).

Eight proof scripts reuse the definitions at the top of another script by executing that part of its source.
They now do so through `code/prefix_loader.py`, which checks that the markers delimiting the part occur exactly
once and writes the SHA-256 of the executed part into the log; the computation is unchanged.

## Short runs

```text
python3 review/verify.py --smoke          # 12 representative checks of the main text: about 2 minutes
python3 review/verify.py --main           # every exact check of the main text that runs in minutes: about 1.5 h
python3 review/verify.py --certificates   # the independent verifiers below: about 10 minutes
python3 review/verify.py --regenerate     # everything (python3 reproduce.py --tier full): about 100 CPU hours
python3 review/verify.py --only ID,ID     # chosen rows, with only the build steps they need
python3 review/tests/test_verifiers.py    # damaged certificates must be rejected (from review/)
python3 review/tests/test_runner.py       # a damaged setup must be rejected (from review/)
python3 review/tests/test_modules.py      # damaged module certificates and kernels must be rejected (15 cases)
python3 review/tests/test_composition.py  # damaged composition code must be rejected (4 cases)
python3 review/tests/test_shared.py       # damaged shared-motif certificates, rules and arithmetic must be rejected (15 cases)
python3 review/tests/test_phaseC.py       # damaged polytope, domain, MAPK and transfer definitions must be rejected (14 cases)
python3 review/tests/test_ledger.py       # partial, failed or stale records must not count (20 cases)
python3 review/ledger.py                  # STATEMENTS.tsv, OBLIGATIONS.tsv and EVIDENCE.tsv
```

`--main` leaves out three checks of main-text results that take hours with the original programs (`T5_conv`,
convergence modules of Theorem 7, 10 h; `P15_W7`, Proposition 16, 10 h; `C174_clamped`, Corollary 26, 2 h) and every
check of Online Resource 1. Since v2.5/v2.6 these three are also proved by `--certificates` in minutes. Measured times are on one core of a 2-core Linux machine.

## Independent verifiers

`python3 review/verify.py --certificates` runs every verifier listed in `VERIFIERS.json` under an audit hook
(`lib/audit_run.py`) and fails if a listed verifier is missing or an unlisted one is present, if no verifier runs,
if a verifier, certificate or model differs from the SHA-256 recorded in `VERIFIERS.json`, if a verifier reads any
file under `code/` or a file not declared as its input, or writes outside `review/out/`, and under `python -O`.
Every check of the verifiers raises an explicit exception (`lib/exact.py`), so none is removed by `-O`.
`tests/test_verifiers.py` damages tables and certificates (20 cases) and `tests/test_runner.py` damages the setup
(6 cases); each must be rejected by a deliberate check.

| Verifier | Result | Method | Time |
| --- | --- | --- | --- |
| `verify_theorem18.py` | Theorem 18 | the determinant rebuilt from the paper (`lib/motif18.py`: laws, kernel rows of Section 2 and 4.6, loading substitution, Cauchy–Binet); the 846 patterns enumerated and their coefficients recomputed (120 nonzero, 726 zero); tables S1 and S2 matched one to one (ids, monomials, formulas, vertex values, formula ids); shift invariance and affinity; 179 sign certificates (`certificates/theorem18.json`) checked as exact identities over three proved base inequalities; unsafe-side targets and the weight argument | 10 s |
| `verify_modules.py` | Theorem 7, module certificates (rows `T5_mod`, `T5_conv`) | kernel determinants of size k <= 4 in effective coordinates (see Phase B below); every coefficient multi-affine and >= 0 at every vertex | 220 s |
| `verify_composition.py` | Theorem 7, Lemmas 8-10 and the induction step | exact identities of kernel determinants of composed networks; direct certificates of five composed networks; a second implementation (python-flint) of all module kernels | 95 s |
| `verify_shared.py` | Proposition 11 (rows `P9`, `P9_scope`), Corollary 26 safe side (`C174_clamped`), Proposition 16 (`P15_W7`) | the General Kernel Reduction Lemma (`notes/GENERAL_KERNEL_LEMMA.md`) for shared enzymes: k x k determinants (k <= 6) with W symbolic; Proposition 16 per flux-direction box (14 at W = 7, 2 at W = 3 + sqrt 19, exact signs in Q(sqrt 19)); controls below every bound; the scope counterexample of Proposition 11 recomputed | 160 s |
| `verify_phaseC.py` | the domain conditions of Propositions S122-S124 (`P144_dom`), Corollary 26 by Theorem 12 and its unsafe side (`C174_unsafe`); the root polytope lemma; the exterior transfer of Theorem 25 (regression) | `notes/DOMAIN_LEMMA.md`: the domain bounds equal beta of the rule forms, below the largest root, for all sizes (each step checked symbolically); the Lemma 8 identity of the cascade and the hypotheses of Theorem 12; the leading coefficient (W - 7)/2 along the archive's family, exact in Q[s, W]; `notes/ROOT_POLYTOPE_LEMMA.md`, `notes/EXTERIOR_TRANSFER_THEOREM.md` | 75 s |
| `verify_mapk.py` | Section 7, Table 4 | Krawczyk inclusion, disjoint positive boxes, Lyapunov diagonal dominance, inertia by exact LDLᵀ, saddle loadings, equal affinities; `fractions` only | 2 s |
| `regress_theorem18_small.py` | regression, not a proof | the formulas against the full determinant of the networks (1,1), (2,1), (1,2), (2,2), built from the reactions, with positions from the flux ratios by the formulas of Section 2 (3,200 coefficients) | 85 s |

The generator of the sign certificates (`generators/gen_theorem18_certificates.py`) searches; the verifier does
not search and does not import the generator. The recomputed formulas agree with the table written by the original
program (`code/univ_coef.py`), which uses a different algorithm (a symbolic 4 × 4 determinant), so two independent
implementations give the same 120 formulas.

## Statements, obligations and evidence

`review/ledger.py` writes three layers. `STATEMENTS.tsv` lists the 179 numbered results of the paper (and the
example of Section 7), each with the computational obligations that support it; 101 rest on hand proofs (or numerical
rows) only. `OBLIGATIONS.tsv` has one line per row of `checks.tsv` (kind, whether it is needed or a cross-check, the
statement, its dependencies and its status), plus the analytic steps of Theorem 7 with their finite checks.
`EVIDENCE.tsv` has one line per piece of evidence, with its source and, for a rejected log, the reason. A rerun log
counts only if its recorded command equals the row's command, its output satisfies the row's pattern, and it does not
record a failure; it is RERUN_VERIFIED only if the exit status is recorded too (the driver ends every log with
`#@ end exit=... verdict=...`). Rows whose runs were split or interrupted are judged part by part (`RUN_PARTS.tsv`:
every part must pass, chunk counts must add up, no part twice); logs of the original runs count only where
`RUN_PARTS.tsv` links them. Verifier results count only if listed, with their SHA-256, in `out/RUN.json` of a complete
run with the current verifier versions; `verify.py --certificates` empties `out/` first. A log with only start lines,
such as `reference_logs/release_check/P143.log`, supports nothing (permanent test in `tests/test_ledger.py`).

Today, of the 116 needed computational obligations (119 exact rows; `T18_cfg`, `T18_route` and `T18_scan` are
independent cross-checks of `T18_hull` and not counted): 14 are verified independently (Theorem 18: 4 rows; Section 7:
2; Theorem 7 modules: 2; Proposition 11: 2; Corollary 26: 2; Proposition 16: 1; the domain conditions `P144_dom`: 1,
by a proof for all sizes), 10 rest on reruns with command, output and exit status recorded, 83 on reruns whose logs
record the output but not the exit status (or not the command), and 9 on the logs of the original runs alone. The archive as a whole is therefore **not**
independently verified. The composition argument of Theorem 7 (Lemmas 8-10, the forest induction) is an analytic proof;
`verify_composition.py` checks it on five networks, which is not a certification of the general induction
(`notes/COMPOSITION_AUDIT.md`). (v2.4 reported 129/108/11 by counting the existence of a log file; superseded.)

## Phase B: the module certificates by kernel determinants

For a route E + S <-> E:S <-> E + Q write sigma = f1 + b2, phi = f1 f2/sigma, beta = b1 b2/sigma, alpha = f1/sigma, and for
a step with kinase routes K and one phosphatase route P, D = sum_K beta + phi_P and v_K = (phi_K - beta_K)/D. Then
(`lib/modkernel.py`, checked in `verify_modules.py`):

1. *Kernel.* The rows z_{E:S} = z_E + alpha z_S + (1 - alpha) z_Q and z_Q - z_S = sum_K v_K (z_K - z_P) span ker S K~ (checked
   exactly; dimension k because kappa != 0).
2. *Factorization.* kappa = det (S K~)[dep, dep] = (-1)^r prod sigma prod D exactly, so
   (-1)^r e_r(M) prod x = prod sigma prod D * det(L X R~(v, alpha)), a k x k determinant (k = 4, 3, 2 for both kinases
   conserved, one clamped, both clamped). The factor is positive: the sign normalization is exact, and at detailed
   balance (v = 0) every coefficient is positive, as it must be.
3. *Effective-flux polytopes.* The realizable (v, alpha) are exactly the product over steps of (-1, 1) (one kinase) or the
   open hexagon |v_a|, |v_b|, |v_a + v_b| < 1 (two kinases), times (0, 1) for every alpha: necessity is |J| < D, sufficiency
   an explicit construction (checked exactly near every vertex). The hexagon is the exact closure, not an outer hull.
4. *Multi-affinity.* R~ is a constant matrix plus one rank-one update per step, so every coefficient (after
   x_E = u_E + W sum of E's complexes) is affine in each step's v and in each alpha, and is >= 0 on the realizable set iff
   it is >= 0 at the vertices of the closure (conv1: 48, prime: 64, convdual: 2,304, 3-site: 512).
5. *Result.* All 18 modes of the single, dual and 3-site cycles (W = 1, 1, 2) and of conv1, prime and convdual (W = 1)
   pass; (I) at W0 implies (I) at every W >= W0 (u -> u + (W - W0) sum C). Below the bounds the same test fails
   (3-site at W < 2, dual, prime and convdual at W < 1), so the bounds are where the test says.
   This proves (I) in the sense used by Lemmas 8-10 (coefficients that are functions of the rates, nonnegative at every
   steady state); the original programs prove the stronger statement with the rates expanded in flux rays.

`verify_composition.py` checks Lemmas 8, 9 and 10 and one induction step as exact polynomial identities between these
determinants (before the substitution of the connecting form, all with sign +), and certifies five composed networks
directly. Datasets in `research/`: MODULE_KERNELS, EFFECTIVE_FLUX_POLYTOPES, RANK_ONE_UPDATES, MULTIAFFINE_CERTIFICATES,
MODULE_COEFFICIENTS, MODE_SYMMETRIES, CRITICAL_EQUALITIES, FAILED_REDUCTIONS, COMPOSITION_IDENTITIES,
COMPRESSION_CANDIDATES (generators in `generators/`). Benchmarks: `benchmarks/BENCHMARKS.md`.

`research/theorem18_structure.json` keeps the
patterns, formulas and critical equalities of Theorem 18 for later work on shorter proofs.

## Shared enzymes (v2.6)

`notes/GENERAL_KERNEL_LEMMA.md` proves, for every feed-forward network of reversible two-step routes (external enzymes
may be shared and clamped): the kernel rows, kappa = (-1)^r prod sigma prod D (so the sign normalization is exact),
the product structure of the realizable (v, alpha) and the multi-affinity of the coefficients. The vertex test then
certifies parallelP and sibP at W = 1, the dual -> dual module with a shared phosphatase at W = 7 (standalone and
with E1 clamped), and the 3-site -> single motif per flux-direction box. Relation to the original certificates: those
expand the rates in flux rays and test a stronger, sufficient statement; the vertex test proves (I) with coefficients
that are functions of the rates, which is what the proofs use. Research data (not claims of the paper): the threshold of
the vertex test for the 3-site -> single motif depends only on the number of reversed upstream steps (0: 4, 1: 3,
2: (3 + sqrt 33)/2, 3: 3 + sqrt 19; `research/FLUX_DIRECTION_DOMAINS.json`), and the critical coefficient at
3 + sqrt 19 carries the factor W^2 - 6W - 10.

## Phase C1 (v2.7)

* `notes/ROOT_POLYTOPE_LEMMA.md`: the effective-flux region of a step is the root polytope conv{e_i - e_j} (type A).
* `notes/DOMAIN_LEMMA.md`: the domain conditions Bj1x and BL1x of Propositions S122 and S123 are the coefficients beta of
  the rule forms of Theorem 25, strictly below the largest roots, for all sizes, T, j and parities. This settles the row
  `P144_dom`; it does not settle the coefficient tests of P144 and Propositions S122-S124 themselves.
* Corollary 26: the hypotheses of Theorem 12 are checked for the cascade (the pair module is the certified sharedPdd,
  attached only through KKKp), and the unsafe side's leading coefficient (W - 7)/2 is recomputed exactly. The exact MAPK
  example of Section 7 (`verify_mapk.py`) is a separate statement; sharpness under a common affinity is not claimed.
* `notes/EXTERIOR_TRANSFER_THEOREM.md`: the 20-state transfer of Lemma S52 derived from the kernel determinant by
  exterior algebra (states sum_j Lambda^j A (x) Lambda^j B), with a generator of the tier operators (`lib/transfer.py`)
  that reproduces the determinant exactly for T = 2..6. (v2.8: the vertex letters and generator cones are rebuilt from
  it, below.)

## Phase C2 (v2.8)

Lemmas S55, S56 and S57 (rows `L77`, `L78`, `L79`) are now proved independently of `code/`:

* `notes/POSITION_HULL_LEMMA.md` (C3A): the column templates of every tier, derived from the kernel and checked species
  by species; hexagon = triangle - triangle, so after a translation every position lies in n Delta_1; letters are affine
  in each position block and in kappa (rank-one update). The hull vertices serve the safe side only.
* `notes/TRANSFER_SIGN_GAUGE.md` (C3B): our transfer = Lemma S52 letter by letter; Theorem S53's letters are D T D with
  the t-free gauge D(s) = (-1)^((j-1)(u+pi)). The t-dependent factor printed in the proof of Theorem S53 was not the
  letter-wise relation; the manuscript is corrected (the conclusion for words stands).
* `lib/letters.py`, `verify_letter_algebra.py` (C3C): the 79 + 728 + 271 vertex letters generated from the templates,
  with a completeness check of the monomials, stored in `research/TIER_LETTER_DATABASE.json` (our convention).
* `verify_generator_cones.py` (C3D): 686 exact certificates, every letter a nonnegative combination of 33 + 282 + 77
  generators on n >= 1, W >= 2n - 1 (`notes/GENERATOR_CONES.md`); the generator rays equal the archived ones.
* `verify_levels.py`, `verify_prefix_end.py` (C6-1, C6-2): Lemmas S56 and S57. Lemma S56's level-3 consequence needs the
  state (1,1,0; 1,1,0), which the text did not name; corrected in the manuscript (`notes/LEVELS_PREFIX_GRAMMAR.md`).
* `verify_word_grammar.py` (C6-3): every word of every closed or open-start path lies in one of the proof classes of
  Section S3 (finite automaton). This is word coverage only; the values are the cited propositions, and Proposition S59
  is a separate obligation.
* C4: level blocks, reachability and observability (`research/LEVEL_BLOCK_MATRICES.json`, `REACHABILITY_BY_LANGUAGE.json`);
  exterior duality and orthant cones fail (`research/FAILED_REDUCTIONS.json`).
Negative tests: `tests/test_letters.py` (18 damaged inputs). This does not certify Theorem S151: its words are still
checked by the original programs (Section S3.5 onwards).

## Phase C3 (v2.9)

Proposition S121 (row `P143`, 360 min in the original programs) is proved independently of `code/`
(`verify_core_d23.py`, `notes/P143_CORE_D23.md`): the 12,960 kind-(d) core tails are rebuilt from the letter database
(3,384 K rows and 3,384 P rows), the P rows are shown to be exactly the mirror images of the K rows (Lemma S72), so the
649,728 cases reduce to 324,864, and each passes the bilinear strip lemma (`lib/bilinear.py`) by an exact coefficient test,
with no lower bound for rho needed. Premises from the paper's hand proofs: Lemmas S78, S99, S108, S126 and the box
constants of Proposition S109. The text of Propositions S121 and S122 now names the four letters. Negative tests:
`tests/test_core_d23.py`. Checkpoint of the phase: `review/CHECKPOINT.md`.

## v2.10

Proposition S122 (row `P144`, 480 min in the original programs) is proved independently of `code/`
(`verify_core_d1.py`, `notes/P144_CORE_D1.md`): the 5,580 U parts of the kind-(d) tails, closed under the mirror of
Lemma S72 (2,790 pairs), are tested for (C1) with the sided bounds in the four parity classes; Bj settles 21,700 of the
22,320 representative cases, Bj1x 617, K3 3. Lemma S108 is now proved for every length (`notes/SIMILARITY_LEMMA.md`),
and the regions of P144 are identified with the coefficients beta_j, beta_{j+1}, beta_L (or bounded by beta - 1). The
analytic premises that remain hand proofs of the paper are listed in `review/PREMISES.tsv`. `verify.py --certificates`
now has the modes `full`, `incremental` (reuses a verifier's passing run when the verifier, every file it read, the
interpreter and python-flint are unchanged) and `smoke` (fast verifiers in an isolated copy).

## v2.11

Proposition S123 (rows `P145_par`, `P145_c2`, `P145`; in the original programs 8,000 random similarities, 180 min and
600 min) is proved independently of `code/`. The parametrization of the top family is proved for every length
(`notes/TOP_PARAMETRIZATION.md`, `verify_premises.py` section TOP). The top-tier tails are rebuilt from the letter
database (`lib/core_t.py`; 47,040 tails, 12,096 K rows, 12,096 P rows = their mirror images, 19,920 U parts in 9,960
mirror pairs). theta_{L-1} = (n_L + 1)/(W - n_L + 1) is exact, so every case is one polynomial test with no rho bound:
(C2)/(C3) on 3 x 12,096 x 32 cases are recomputed without a certificate (`verify_core_t23.py`), and (C1) is verified on
4 x 19,920 representative cases (`verify_core_t1.py`, `certificates/core_t1.json`; Bj 77,991, BL1x 1,689). The prefix
enters only through X', Z'; testing on the larger region {Z' >= 1, X' >= Z' + 1} is valid by containment and halves the
size of the region polynomials. Two more premises are proved for every size: delta - beta <= n_L X_{L-1} of Lemma S112
(`notes/S112_INEQUALITY.md`) and the per-letter step of Lemma S126 (`notes/S126_POLYTOPE.md`). The modules of v2.10
(`lib/core_d.py`, `lib/c1.py`, `lib/c23.py`) are unchanged, so their verified runs are reused by `--mode incremental`;
the new code is in `lib/core_t.py`, `lib/c1t.py`, `lib/c23t.py`. Negative tests: `tests/test_core_t23.py`,
`tests/test_core_t1.py`, `tests/test_premises.py`.

## v2.12

Proposition S124 (rows `P146a_par`, `P146a`, `P146b_c2`, `P146b_top`, `P146b_j1`; in the original programs 8,000 random
similarities and up to 25 h of computation) is proved independently of `code/`. (a) j = L - 4: the parametrization holds
for every size (e1 = 0, P1'' = n_{j+2} + 1; `verify_premises.py` TOP2), (C2)/(C3) are cases of P145_c2 (the two-tier
similarity is a vertex of its family), and (C1) is verified on 39,840 cases (`verify_core_a1.py`). (b) j = L - 3: the
suffix has two explicit tiers (`lib/short.py`): the one-tier similarities are exact, theta and rho are the exact box values
of Lemma S99 (item 1 now proved for every length, `notes/S99_BOX.md`), and a test linear in rho is required for every
rho >= rho_bar. (C2)/(C3): 580,608 cases (`verify_core_b23.py`); (C1): 39,840 and 39,504 cases (`verify_core_bt1.py`,
`verify_core_bj1.py`). The (C1) search and verification share `lib/c1run.py`. The induction step of Lemma S64 is proved for
every n (`notes/S64_STEP.md`). Negative tests run through `tests/dmg.py`: a damage of a source file counts only if the
damaged lines are executed (a probe with sys.monitoring, also in forked workers); in v2.11 one damage sat in code that the
verifier under test does not run. See `benchmarks/BENCHMARKS_v2.12.md`.

## v2.13

(H1) of Proposition S58 is proved for every length: Proposition S59 (row `P81`) by `verify_h1.py` with `lib/h1.py`, which
evaluates the forms of Theorem 25 on finitely many symbolic layouts (explicit end tiers and generic blocks; a block of
m >= 2 tiers is parametrized by its alternating sum d >= 1 and c - d >= 2, Fact 2, proved by induction), and the short paths
(row `T173`). The same layouts give the lower bounds of W* of Lemma S112 and Proposition S113 for every length. Lemma S64 is
proved for every t (base t = 1 added), and with it the sided bounds of h_t that every (C1) test uses
(`notes/SIDED_BOUNDS.md`). The premises of the verified rows are normalized to premise ids (`PREMISE_IDS.tsv`), and the
remaining proof map of Theorem S151 is `S151_MAP.tsv` (`s151_map.py`).

## v2.14

The transport through dead letters of Section S3.8 is proved once, as one lemma on a table of margins
(`verify_transport.py`, `lib/transport.py`, `notes/TRANSPORT.md`): the affine rule (shrinks multiplied by |g|, sides
exchanged for g < 0) and 192 exact margins give Lemmas S127, S128, S130 and S133, the start for j even, the extra 1 on the
side that carries D X (row `P156x`; the archived command of that row did not exercise it), the kappa bound and the shrinks of
Corollary S129 and Proposition S134 for every length; Lemma S125 (row `L147`) is checked from the 219 rise letters, with its
domain W + 1 >= 8 n_j X_{j-1} proved. The exit generators (rows `C157_e` and `C157_d2`, the latter supported until now only
by the original log) are proved by `verify_exit.py` with `lib/exitd.py` in 24 configurations (`notes/C157_D2.md`; three of
the archived configurations have an impossible parity, eight are duplicates). For even T, W* + 1 >= beta_main is proved
(beta_main > delta_main). Row `C157_d1` (non-exit letters) and the coverage rows remain: 6 of the 10 (column, block) parts close
in the simple charts; the 4 parts with |x2| = n_L + 1 need finer charts.

## What still needs the original programs

The proof of the safe side of Theorem 25 and the other long checks of Online Resource 1 (Section S3) are checked only
by regenerating them with `code/`. `notes/PHASE_C_PLAN.md` and `research/PHASE_C_SURVEY.json` prepare their
independent verification; `PROOF_MAP.tsv` shows, for each, the files a reader has to trust today.
