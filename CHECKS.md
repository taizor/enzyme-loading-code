# Checks

Result numbers are those of the paper; the numbers of the working draft, used in the scripts' comments and the original logs,
are in brackets (see CONCORDANCE.md). Rows of Sections 2-4.10 and 5 come first after the build rows; SECTIONS.md lists
the scripts of every result of those sections.

| id | results | tier | min | command | expected output contains |
| --- | --- | --- | --- | --- | --- |
| B_vletters | build: level letters | build | 1 | `python3 ksp_vletters.py` | `.` |
| B_tgens | build: generator letters (Lemma 77) [draft 70] | build | 4 | `python3 ksp_tgens.py first && python3 ksp_tgens.py mid` | `.` |
| B_tails | build: canonical tails (Prop 89, Thm 95, 96) [draft 81; 88, 89] | build | 1 | `python3 ksp_tails_sym.py` | `.` |
| B_lastcone | build: last-cone generators | build | 1 | `python3 ksp_lastcone.py 1 && python3 ksp_lastcone.py 2` | `.` |
| B_alltails | build: level-1 tails (Thm 98) [draft 91] | build | 1 | `python3 ksp_alltails.py` | `4752 tails` |
| B_alltails2 | build: level-2 tails (Thm 110) [draft 103] | build | 5 | `python3 ksp_alltails2.py` | `52877 distinct nonzero tails` |
| B_rise2sym | build: rise at L-2 (Prop 113) [draft 106] | build | 2 | `python3 ksp_rise2_sym.py` | `52877 tails loaded` |
| B_uhull2 | build: U hull (Prop 114) [draft 109] | build | 1 | `python3 ksp_uhull2.py` | `32866 distinct U parts` |
| B_rise2num | build: the 48 coupled tails of Prop 113 (numerical selection; every other tail is certified exactly) [draft 106] | build | 1 | `python3 ksp_rise2_num.py 200` | `negatives by parity` |
| B_tailV | build: canonical tail V (Prop 112) [draft 105] | build | 1 | `python3 ksp_tail_V_build.py` | `== V` |
| B_tailII | build: canonical tail II at level 1 (Prop 89) [draft 81] | build | 1 | `python3 ksp_tailII.py` | `.` |
| B_tailIIp | build: second essential tail (Prop 99) [draft 92] | build | 1 | `python3 ksp_tailIIp.py save` | `.` |
| T4_kernel | Thm 4 (kernel, sign rule and loading <= 1/(n-1) on random states, n = 4-6; numerical check) | standard | 3 | `python3 nsite_general_check.py 6` | `n=6: kernel residual max .*stable sign 60/60 && n=4: .*stable sign 60/60` |
| T4_rates | Thm 4 (per-rate threshold on random rate sets; numerical check) | quick | 1 | `python3 nsite_exact_threshold.py 4` | `n=4: 22 rate sets.*wrong sign 22/22.*stable 22/22` |
| T5_mod | Thm 5, Lemma 8 (module certificates: single, dual and 3-site cycles, standalone and clamped; exact) | quick | 2 | `python3 exact_suite.py 1site/standalone 1site/clamped 2site/standalone 2site/clamped 3site/standalone 3site/clamped` | `== 1site/standalone: CERTIFIED && == 2site/clamped: CERTIFIED && == 3site/standalone: CERTIFIED \(0 wrong-signed of 3664872 && == 3site/clamped: CERTIFIED && !FAILED` |
| T5_conv | Thm 5, Lemma 7 (two-kinase and convergence modules, all input modes; exact) | full | 600 | `python3 exact_suite.py conv1/none conv1/Ka conv1/Kb conv1/KaKb prime/none prime/Ka prime/Kb prime/KaKb convdual/KaKb convdual/Ka convdual/none` | `== conv1/KaKb: CERTIFIED && == prime/KaKb: CERTIFIED && == convdual/none: CERTIFIED && !FAILED` |
| T5_num | Thm 5, Lemmas 6-8 (identities and cascades of 30 and 43 species at 40 digits; numerical check) | quick | 1 | `python3 compose_check.py && python3 compose_gen.py && python3 tree_check.py 30` | `sign\(det G3\) \* sign\(\(-1\)\^r e_r\) over samples: \{\(1,\)\} && 4tier: species 30.*all stable sign && tree3: species 43.*all stable sign` |
| P9 | Prop 9 (parallel and sibling sharing; exact certificates) | standard | 18 | `python3 exact_suite.py parallelP sibP` | `== parallelP: CERTIFIED && == sibP: CERTIFIED \(0 wrong-signed of 30961440 && !FAILED` |
| P13_faces | Prop 13, Thms 11, 12 (exact leading faces along the families: unsafe sides of four thresholds) | standard | 18 | `python3 face_run.py 1 1 fwd && python3 face_run.py 2 1 rev && python3 face_run.py 3 1 rev && python3 face_run.py 2 2 fwd` | `score \+2\.90: stable-oriented face polynomial  32\*\(W - 2\) && score \+3\.50: stable-oriented face polynomial  128\*\(W\*\*2 - 3\*W - 6\) && score \+3\.50: stable-oriented face polynomial  1024\*\(W\*\*2 - 6\*W - 10\) && score \+2\.90: stable-oriented face polynomial  2048\*\(W - 7\)` |
| P15_W7 | Prop 15 (3-site -> single: all 16 flux patterns at W = 7, which covers the 14 that are not fully reversed; exact) | full | 600 | `python3 gencert3.py sharedP31 7 1 16 0 16` | `16 patterns && !\b[1-9]\d* wrong-signed` |
| T18_univ | Thm 18 (the 120 universal formulas of 846 type patterns) | quick | 1 | `python3 univ_coef.py` | `nonzero universal formulas: 120` |
| T18_hull | Thm 18 (hull lemma: 179 vertex values, all >= 0 at W*) | quick | 1 | `python3 hull_proof.py` | `Lemma U: 120 formulas; translation invariant per chain: 120; affine in every position: 120 && hull vertex values: 179 distinct && ALL VERTEX VALUES >= 0 AT W_c: True` |
| T18_tables | Thm 18 (tables of the formulas and the vertex values) | quick | 1 | `python3 hull_tables.py` | `S1: 120 rows; S2: 179 rows` |
| T18_unsafe | Thm 18 (unsafe side: Newton-polytope vertices at the two mechanisms) | quick | 1 | `python3 unsafe_vertex_proof.py` | `equals c_rr: True && equals W - a: True` |
| T18_cfg | Thm 18 (configuration route: 385 configurations) | quick | 1 | `python3 univ_reduce.py` | `configurations: 385  non-multi-affine: 0` |
| T18_scan | Thm 18 (direct vertex scan of all 96 sizes with n_up <= 12, n_down <= 8) | standard | 34 | `python3 univ_scan.py 12 8` | `\(12,8\): W_c = 111\.850682 \(W_rr\); configs negative at W_c: 0 && !configs negative at W_c: [1-9] && !min just below: [0-9]` |
| T18_route | Thm 18 (configuration route: 29,275,536 cases, 217 polynomials, 434 LP certificates re-verified in exact rationals) | standard | 4 | `python3 univ_prove.py && python3 univ_lp2.py && python3 univ_verify_certs.py` | `29275536 .*failing coefficient-positivity at W = a \+ t: 79632 in 25 configurations && distinct failing polynomials: 217 && \[0,217\) certified 217; uncertified 0 && verified 434 region certificates for 217 polynomials; failures: 0` |
| T18_states | Thm 18 (true Jacobians at 150 digits between 1/W_rr and 1/a; numerical check) | quick | 2 | `python3 rr_state_check.py 6 4 31.4 10 1e-5 150 && python3 rr_state_check.py 8 5 50 10 1e-5 150 && python3 rr_state_check.py 8 5 51 10 1e-5 150` | `\(6,4\): a = 31.*max loading 0\.031847134 && largest real parts: \['2\.18023e-9 && \(8,5\): a = 49, W_rr = 50\.772609, W = 51\.0[^\n]*\n\s*sign of \(-1\)\^r e_r: 1 ` |
| L64 | Lemma 64 (dominant tier, T = 4-7, and the threshold band; numerical check) | quick | 1 | `for T in 4 5 6 7; do python3 ks_dom3.py 1 $T 300 dom; done && python3 ks_band_probe.py` | `T 7: dominant sizes .*violations 0 \{\}; finals bad \{\} && !violations [1-9] && max a\*D/n over the band: \(0\.2495` |
| C65 | Cor 65 (entered part, T = 4-7 and 9; numerical check) | quick | 1 | `for T in 4 5 6 7 9; do python3 ks_entered_phase.py 1 $T 100 rand; done` | `T 9 rand: sizes 100;.*bad \{\} && !bad \{'` |
| L66 | Lemma 66 (sub-path monotonicity: 41,107 pairs to T = 24, numerical; forms symbolic for T <= 12) | standard | 11 | `python3 ks_submono_num.py 1 400 && python3 ks_form_mono.py 12` | `pairs 41107, violations 0, max ratio 0\.6177 && T = 12: open so far 0 \[\]` |
| S5_switch | Section 5 (the bistable MAPK switch: eigenvalues, loadings, the two stable states; rebuilds the data file) | quick | 1 | `python3 mapk_dyn.py` | `largest class eigenvalues: \[ 0\.082174 -1\.508173 -4\.762395\] && 'P': np\.float64\(0\.499\) && Kpp/K_tot = 0\.0026 && Kpp/K_tot = 0\.7611 && saddle: Kpp/K_tot = 0\.0166` |
| C174_unsafe | Cor 174 (unsafe side: exact leading coefficient (W - 7)/2 in the 21-species cascade) | quick | 1 | `python3 mapk_lead.py` | `leading coefficient = \(W - 7\)/2` |
| C174_clamped | Cor 174 (safe side: shared-phosphatase dual -> dual module with its input clamped at W = 7, 16 patterns; exact) | full | 120 | `python3 cert_clamped.py sharedPdd E1 7 1 8 0 16` | `16 patterns && !\b[1-9]\d* wrong-signed` |
| FIG | Figures 3, 4 and 6 (drawn from the exact formulas and from the data file of Section 5) | quick | 1 | `python3 fig_constants.py fig3_constants.pdf && python3 fig_threshold_map.py fig4_threshold_map.pdf && python3 fig_mapk_switch.py fig6_mapk_switch.pdf` | `n_down = 2: W_rev first exceeds a at n_up = 5 && positive real part on the unstable branch: \[1\] && folds at P total \[np\.float64\(13\.676\), np\.float64\(31\.571\)\] archived 14\.326` |
| P103_sym | Prop 103 (U hull certificates, pass 1) [draft 96] | quick | 8 | `python3 ksp_uhull_sym.py` | `certified 1254 of 1310; open 56` |
| P103_sym2 | Prop 103 (U hull certificates, pass 2) [draft 96] | quick | 3 | `python3 ksp_uhull_sym2.py` | `second pass: certified 56, still open 0` |
| P103_verify | Prop 103, Thm 110 (independent re-check of the 1,310 certificates) [draft 96; 103] | quick | 7 | `python3 ksp_uhull_verify.py` | `1310 certificates re-checked, 20 vertex tails, 1330 U parts in all; failures: 0; uncovered: 0` |
| P103_uvert2 | Prop 103 (identities and bounds, 3,000 sizes; numerical check) [draft 96] | quick | 1 | `python3 ksp_uvert2.py 3000` | `3000 sizes, two W each: identity/hypothesis violations 0, bound violations 0, s_f < bound 0, s_f < exact h 0` |
| P105 | Prop 105, Thm 110 (1,178 K/P parts) [draft 98; 103] | quick | 5 | `python3 ksp_c2_sym.py` | `certified: 1178  not certified: 0` |
| T106 | Thm 106 (first-family tails: 204 direct, 16 by a generator, 20 open) [draft 99] | standard | 13 | `python3 ksp_f1_sym.py` | `certified by generator: \{'0': 204, 'S II': 5, "II'": 3, "S II'": 3, 'II': 5\} ; open: 20` |
| T107 | Thm 107 (18 of the 20 open tails) [draft 100] | quick | 8 | `python3 ksp_f1_gen.py` | `\('open', True\): 18` |
| P108 | Prop 108 (second essential tail, 23 conditions) [draft 101] | quick | 1 | `python3 ksp_iip_E.py` | `II' entering letters and X letters: ALL PASS && !: fail` |
| P109 | Prop 109 (the last pair of tails) [draft 102] | quick | 1 | `python3 ksp_lastpair.py` | `\(C2\) K row \(Proposition 98 inequalities\): pass && \(C3\) P row \(Proposition 98 inequalities\): pass && !: fail` |
| L111 | Lemma 111 (three vertex formulas, 300 sizes; numerical check) [draft 104] | quick | 1 | `python3 ksp_uvert3_sym.py check 300` | `mismatches 0` |
| P112_sym | Prop 112 (identity, T = 4, 6, 8, 10) [draft 105] | quick | 1 | `python3 ksp_V_checks.py sym 10` | `T = 10: s_f - \(a\+1\) beta_\(L-3\)\(z~, x~\) == Q_L: True && !False` |
| P112_num | Prop 112 (300 sizes; numerical check) [draft 105] | quick | 1 | `python3 ksp_V_checks.py num 300` | `violations 0` |
| P113_kp | Prop 113 (24 K/P rows) [draft 106] | quick | 1 | `python3 ksp_rise2_kp.py` | `24 rows: 24 proved, 0 open` |
| P113_vert | Prop 113 (44 hull vertices) [draft 106] | quick | 1 | `python3 ksp_uvert3_sym.py` | `32659 .* odd T: L && !None` |
| P113_cert | Prop 113 (3,789 U parts in cones of proved ones) [draft 106] | quick | 3 | `python3 ksp_rise2_cert.py` | `left 125` |
| P113_open | Prop 113 (the last 125 U parts) [draft 106] | quick | 1 | `python3 ksp_rise2_open.py` | `125 open U parts: 125 proved directly, 0 left` |
| P113_bad | Prop 113 (48 coupled tails, entering words) [draft 106] | quick | 1 | `python3 ksp_bad_sym.py` | `E \['L && !E None` |
| P114_cone | Prop 114 (42 cone certificates) [draft 109] | quick | 1 | `python3 ksp_bad_cone.py` | `44 non-extreme bad U parts: 42 certified in a cone` |
| P114_sym | Prop 114 Step 3 (identities and signs) [draft 109] | quick | 1 | `python3 ksp_dead_prop.py sym` | `identity True && !False` |
| P159 | Prop 159 (closed words that do not rise) [draft 159] | quick | 1 | `python3 ksp_norise_proof.py` | `0 violations && sec 3: VERDICT all mixed U parts certified: True && for rows 26, 27, 29 at every tau: True && !at every tau: False && coupled bound for the dead-certificate rows: True` |
| P161_13 | Prop 161 Steps 1 and 3 (rise at tier 0) [draft 161] | quick | 1 | `python3 ksp_i_fullproof.py` | `alive coupled checks: 312 failures: \[\] 0` |
| P161_2 | Prop 161 Step 2 (dead words, X stops) [draft 161] | quick | 1 | `python3 ksp_i_deadabs.py` | `abstract dead certificates: 56 pairs, failures: 0` |
| P161_2x | Prop 161 Step 2 (dead words, C1/FC stops) [draft 161] | quick | 1 | `python3 ksp_i_deadabs.py extra` | `abstract dead certificates with C1/FC stops: 56 pairs, failures: 0` |
| L163a | Lemma 163(a) [draft 162] | quick | 1 | `python3 ksp_iii_inclsym.py && python3 ksp_iii_incl2.py` | `uncertified: \[\(130, 'R1'\), \(132, 'R1'\), \(172, 'R1'\), \(174, 'R1'\)\] && letter 132: .*endpoints certified: True, True && letter 172: .*endpoints certified: True, True && letter 130 triangle: \[\( && mirror triangle: \[\(` |
| L163b | Lemma 163(b) [draft 162] | quick | 1 | `python3 ksp_iii_box.py` | `open K/P start rows: 48 failures: \[\]` |
| L165 | Lemmas 165, 168(b) (hand steps) [draft 164, 167] | quick | 1 | `python3 ksp_iii_handsteps.py` | `ALL HAND STEPS CHECKED: True` |
| P166 | Prop 166 (final step of the rise, 150 cases) [draft 165] | quick | 4 | `python3 ksp_iii_finalcert_e.py` | `cases: 150 failing: \[\]` |
| P167 | Prop 167 (dead post-rise rows, 144 cases) [draft 166] | quick | 4 | `python3 ksp_iii_sigdeadcert.py` | `cases 144 failing 0` |
| L168_0 | Lemma 168 (base case) [draft 167] | quick | 1 | `python3 ksp_iii_oct0.py` | `live rows: 48 failures: 0` |
| L168_a | Lemma 168(a) (support recursion) [draft 167] | quick | 1 | `python3 ksp_iii_octproof.py` | `^failures: 0` |
| P169a_0 | Prop 169(a), even parity (288 cases) [draft 168] | full | 54 | `python3 ksp_iii_sigalivecert.py 0` | `forms 121 cases 288 failures 0` |
| P169a_1 | Prop 169(a), odd parity (288 cases) [draft 168] | full | 56 | `python3 ksp_iii_sigalivecert.py 1` | `forms 121 cases 288 failures 0` |
| P169b_0 | Prop 169(b), even parity [draft 168] | full | 18 | `python3 ksp_iii_kpboxcert.py 0` | `failures 0` |
| P169b_1 | Prop 169(b), odd parity [draft 168] | full | 18 | `python3 ksp_iii_kpboxcert.py 1` | `failures 0` |
| P170b | Prop 170(b) (open T = 2) [draft 169] | quick | 1 | `python3 ksp_iii_T2f.py` | `nonzero values: 2448 failures: 0` |
| P170a | Prop 170(a) (open T = 3, rise at j = 1) [draft 169] | quick | 1 | `python3 ksp_iii_T3r.py` | `nonzero values: 123226 failures: 0` |
| P172_1 | Prop 172 (one-tier open last letters) [draft 171] | quick | 1 | `python3 ksp_short1.py` | `last letters with a level-0 -> final entry: 26 not positive: 0` |
| P172_c2 | Prop 172 (closed T = 2) [draft 171] | quick | 1 | `python3 ksp_short.py closed 2` | `closed T = 2 : nonzero values 778 failures 0` |
| P172_o2 | Prop 172 (open T = 2) [draft 171] | quick | 1 | `python3 ksp_short.py open 2` | `open T = 2 : nonzero values 4567 failures 0` |
| P172_c3 | Prop 172 (closed T = 3) [draft 171] | quick | 1 | `python3 ksp_short.py closed 3` | `closed T = 3 : nonzero values 28066 failures 0` |
| P172_o3 | Prop 172 (open T = 3) [draft 171] | quick | 1 | `python3 ksp_short.py open 3` | `open T = 3 : nonzero values 206158 failures 0` |
| T173 | Thm 173 (3 -> 2 tier monotonicity; closed one-tier problems) [draft 172] | quick | 1 | `python3 ksp_short_mono.py` | `ALL: True` |
| T96 | Thm 96(a) (steps of the every-odd-T proof, T = 5..13) [draft 89] | quick | 1 | `python3 ksp_id89.py` | `ALL True && !False` |
| T98 | Thm 98, tau = 1 (P_1 = Q_{L+1}, T = 4..12) [draft 91] | quick | 1 | `python3 ksp_id91.py` | `ALL True && !False` |
| C157_b4 | Cor 151, Prop 153: kind (b), j <= L-4 (four parities) [draft 144; 146] | quick | 1 | `for jp in odd even; do for tp in odd even; do echo "== JPAR=$jp TPAR=$tp"; JPAR=$jp TPAR=$tp NONALT=1 KEVEN0=1 python3 -u ksp_transB.py; done; done` | `(failing on every domain: 0 \[\][\s\S]*){4}` |
| C157_btop | Prop 153: kind (b), j = L-3 (6 configurations) [draft 146] | quick | 1 | `python3 diag_d/run_lists.py kindb_top.txt:tbr` | `TOTAL: 6 runs, 6 pass` |
| C157_cb3 | Prop 153: kind (c), largest suffix size >= 3 (18 configurations) [draft 146] | quick | 39 | `python3 diag_d/run_lists.py kindc_b3.txt:cb3r` | `TOTAL: 24 runs, 24 pass` |
| C157_cb12 | Prop 153: kind (c), largest suffix size 1 or 2 (266 runs) [draft 146] | standard | 12 | `python3 diag_d/run_lists.py c_rerun.txt:crr:KIND=c` | `TOTAL: 266 runs, 266 pass` |
| C157_e | Prop 154: kind (e) (18 configurations) [draft 147] | quick | 2 | `python3 diag_d/run_lists.py kinde.txt:ker` | `TOTAL: 24 runs, 24 pass` |
| C157_d2 | Prop 156: kind (d), exit letters (24 configurations) [draft 149] | full | 240 | `python3 diag_d/run_lists.py d2_cases.txt:d2r:"KIND=d2 BFREE=1 DOMS=Bf"` | `TOTAL: 24 runs, 24 pass` |
| C157_d1 | Prop 156: kind (d), non-exit letters (604 runs; the 85 that do not pass are base configurations covered by split lines, see the coverage row) [draft 149] | standard | 126 | `python3 diag_d/run_lists.py ps_I_even.txt:psr:d1 ps_pre_all.txt:psa:d1 ps_pre_r2.txt:psb:d1 ps_c1.txt:psc1:d1 ps_c2.txt:psc2:d1 ps_co.txt:psco:d1 ps_first.txt:psf:d1 ps_II_even.txt:ps2:d1 ps_II_split.txt:ps2s:d1 ps_II_first.txt:ps2f:d1 ps_II_odd.txt:ps3:d1 ps_II_odd_split.txt:ps3s:d1 ps_I_odd.txt:ps4:d1 ps_I_odd_split.txt:ps4s:d1 ps_r1.txt:psr1:d1 ps_r2.txt:psr2:d1 ps_so1.txt:pso:d1 ps_so2.txt:psp:d1` | `TOTAL: 604 runs, 519 pass` |
| C157_d1bnb | Prop 156: kind (d), branch-and-bound splits (bnb/psu_3, psu_4) [draft 149] | standard | 1 | `for i in 3 4; do python3 -u ksp_bnb.py "TEV=i KIND=d D1=1 KEXACT=1 DSUB=a LASTX=1 DOMS=B0,Bf,Blast,Bj,Bh $(cat diag_d/bnb/psu_$i.cfg)" A,N0,E2,C,R1E,R1G,R2E,R2G 5 > diag_d/bnb/psu_$i.log 2>&1; tail -n 1 diag_d/bnb/psu_$i.log; done` | `RESULT ALL PASS[\s\S]*RESULT ALL PASS` |
| C157_cover | Prop 156: coverage of the kind (d) splits (73 bases, 142,536 words) and base enumeration [draft 149] | quick | 1 | `cd diag_d && python3 audit_cover_sem2.py && python3 audit_bases.py` | `'base covered': 73 && !UNCOVERED && missing 0` |
| C157_charts | Lemma 152, Prop 153: chart identities of ksp_transG.py [draft 145; 146] | quick | 3 | `python3 diag_d/transG_domcheck.py && python3 diag_d/preh_check.py` | `checked 300 mismatches 0 && ^mismatches 0` |
| C157_audit | Cor 157: independent numerical audit with exact transport intervals (150 random sizes) [draft 150] | standard | 6 | `NS=150 python3 diag_d/audit_transint.py` | `'b': \(0\.0132.*'c': \(0\.0133.*'d': \(0\.0034.*'e': \(0\.5737` |
| L123 | Lemma 123 (51 scalar conditions) [draft 115] | quick | 1 | `python3 ksp_lemma115.py sym` | `51 distinct conditions` |
| L125 | Lemma 125 (closed-form boxes) [draft 117] | quick | 1 | `python3 ksp_lemma117.py closed` | `228 distinct .* failures 0` |
| L147 | Lemma 147 (sided boxes) [draft 140] | quick | 2 | `python3 ksp_lemma117s.py closed 2 4` | `4286 .* failures 0` |
| L149 | Lemma 149 (transport invariant, 96 cases; start for j even, 48 + 44 cases) [draft 142] | quick | 1 | `EXTRA=R python3 ksp_transport.py && EXTRA=R BASE=1 python3 ksp_transport.py && EXTRA=R BASE=1 DEFECT=1 SHM=1 python3 ksp_transport.py` | `96 \(parity, letter, side\) cases, failures 0 && 48 \(parity, letter, side\) cases, failures 0 && 44 \(parity, letter, side\) cases, failures 0 && !failures [1-9]` |
| L150 | Lemma 150 (defect shrink, 88 cases) [draft 143] | quick | 1 | `EXTRA=R DEFECT=1 SHM=1 python3 ksp_transport.py` | `88 \(parity, letter, side\) cases, failures 0` |
| L152 | Lemma 152 (C0 non-carriers with n = 1) [draft 145] | quick | 1 | `NFIX=1 C0ONLY=1 SHF=1 SHM=0 DEFECT=1 EXTRA=R python3 ksp_transport.py && NFIX=1 C0ONLY=1 SHF=1 SHM=0 DEFECT=1 EXTRA=R BASE=1 python3 ksp_transport.py && C0ONLY=1 SHF=2 NMIN=2 DEFECT=1 EXTRA=R python3 ksp_transport.py` | `16 \(parity, letter, side\) cases, failures 0[\s\S]*8 \(parity, letter, side\) cases, failures 0[\s\S]*16 \(parity, letter, side\) cases, failures 0 && !failures [1-9]` |
| P156x | Prop 156 (the extra 1 on the side that carries DX) [draft 149] | quick | 1 | `EXTRA=R XC1=1 SHXLO=1 python3 ksp_transport.py && EXTRA=R XC1=1 SHXHI=1 python3 ksp_transport.py` | `(48 \(parity, letter, side\) cases, failures 0[\s\S]*){2} && !failures [1-9]` |
| P131 | Prop 131 ((C2), (C3) for the core tails of kinds a-c; three domains) [draft 124] | standard | 56 | `for m in gen j1n1 j1n2; do python3 -u ksp_core_c23.py 0 $m 0 1; done` | `(\(C[23]\): 1663 tails, 53216 cases \(similarity x signs\): coefficient test passes 53216; failing tails 0[\s\S]*){6}` |
| P135 | Prop 135 ((C1), lacking-row core tails, two suffix tiers) [draft 128] | full | 14 | `for jp in odd even; do bash ksp_k2_certify.sh $jp; tail -n 1 out/k2fin_$jp.log; done` | `(failing U parts 0, failing cases 0[\s\S]*){2}` |
| P136_dom | Prop 136 (exact domain identities, 3,000 sizes) [draft 129] | quick | 1 | `python3 ksp_k3b_domcheck.py` | `3000 random cases, failures 0 && Bj check: 400 cases, failures 0` |
| P136 | Prop 136 ((C1), lacking-row core tails, >= 3 suffix tiers) [draft 129] | full | 180 | `for jp in odd even; do for tp in odd even; do bash ksp_k3b_certify.sh $jp $tp; tail -n 1 out/k3bfin_$jp$tp.log; done; done` | `(1636 U parts, 3272 cases; failing U parts 0, failing cases 0[\s\S]*){4}` |
| P143 | Prop 143 ((C2), (C3) for the four-letter kind (d) on tier j+1) [draft 136] | full | 360 | `for m in gen j1n1 j1n2; do D4=1 python3 -u ksp_core_d23.py $m K2 c23; done` | `.` |
| P144_dom | Props 144-146 (exact domains Bj1x, BL1x; 600 sizes) [draft 137-139] | quick | 1 | `python3 ksp_d1b_domcheck.py` | `Bj1x check: 600 cases, failures 0 && BL1x check: 600 cases, failures 0` |
| P144 | Prop 144 ((C1) for the four-letter kind (d) on tier j+1) [draft 137] | full | 480 | `for jp in odd even; do for tp in odd even; do bash ksp_d1b_certify.sh $jp $tp; tail -n 1 out/d1bfin_${jp}${tp}_0_1.log; done; done` | `.` |
| P145_par | Prop 145 (parametrization, 8,000 similarities) [draft 138] | quick | 1 | `python3 ksp_t1b_parcheck.py` | `8000 similarity checks at random sizes; failures 0` |
| P145_c2 | Prop 145 ((C2), top-tier kind (d)) [draft 138] | full | 180 | `for m in gen j1n1 j1n2; do G12=1 ONLY='K row' python3 -u ksp_core_t23.py $m K2 c23; done` | `.` |
| P145 | Prop 145 ((C1), top-tier kind (d), lower word >= 3 tiers) [draft 138] | full | 600 | `for jp in odd even; do for tp in odd even; do bash ksp_t1b_certify.sh $jp $tp; tail -n 1 out/t1bfin_${jp}${tp}_0_1.log; done; done` | `.` |
| P146a_par | Prop 146(a) (parametrization, 8,000 similarities) [draft 139] | quick | 1 | `python3 ksp_t1b2_parcheck.py` | `8000 similarity checks at random sizes; failures 0` |
| P146a | Prop 146(a) ((C1), top family with a two-tier lower word) [draft 139] | full | 120 | `bash ksp_t1b2_certify.sh odd even; bash ksp_t1b2_certify.sh even odd; tail -n 1 out/t1b2fin_oddeven_0_1.log out/t1b2fin_evenodd_0_1.log` | `.` |
| P146b_c2 | Prop 146(b) ((C2) with a one-tier word, both families) [draft 139] | full | 360 | `for m in gen j1n1 j1n2; do D4=1 python3 -u ksp_core_d23.py $m K1 c23; G12=1 ONLY='K row' python3 -u ksp_core_t23.py $m K1 c23; done` | `.` |
| P146b_top | Prop 146(b) ((C1), top family, j = L-3) [draft 139] | full | 120 | `for jp in odd even; do bash ksp_dk2_certify.sh top $jp; tail -n 1 out/dk2fin_top_${jp}_0_1.log; done` | `.` |
| P146b_j1 | Prop 146(b) ((C1), tier-(j+1) family, j = L-3; 2 x 8 chunks) [draft 139] | full | 1500 | `for jp in odd even; do bash ksp_dk2_chunks.sh j1 $jp 8; done; tail -n 1 out/dk2fin_j1_*_8.log` | `.` |
| P132 | Prop 132 (hypotheses of Lemma 129 for the core tails) [draft 125; 122] | standard | 24 | `for m in gen j1n1 j1n2; do python3 -u ksp_core_c23.py 0 $m 0 1 hyp; done` | `(1663 tails, 39912 cases \(similarity x signs\): coefficient test passes 39912; failing tails 0[\s\S]*){6}` |
| P133 | Prop 133 (alive words of the core tails with a K or P row) [draft 126] | full | 60 | `for m in gen j1n1 j1n2; do ROWS=KP python3 -u ksp_core_c23.py 0 $m 0 1 E; done` | `(1915 of 1915 distinct, 147920 cases: pass 147920; failing tails 0[\s\S]*){6}` |
| L137 | Lemma 137 (axis supports against the full recursions at 300 random sizes; exact integers) [draft 130] | quick | 2 | `python3 ksp_axis_dead.py 300` | `mismatches 0` |
| P138 | Prop 138 ((C1) for the coupled core tails; 24 exceptions) [draft 131] | full | 8 | `for jp in odd even; do for tp in odd even; do ROWS=coupled bash ksp_k3b_certify.sh $jp $tp; tail -n 1 out/k3bfin_$jp${tp}_cpl.log; done; done; for jp in odd even; do ROWS=coupled bash ksp_k2_certify.sh $jp; tail -n 1 out/k2fin_${jp}_cpl.log; done` | `failing U parts 24` |
| P140 | Prop 140 ((D) for the 24 U parts, j or T odd) [draft 133] | full | 1 | `for c in "odd odd LAZ" "even odd LAZ" "odd even LAE"; do set -- $c; for g in i ii; do echo "== JPAR=$1 TPAR=$2 DOM=$3 GCASE=$g"; ROWS=coupled QQ=1 ONLY=out/k3bfin_bad4_$1$2_cpl.pkl JPAR=$1 TPAR=$2 DOM=$3 GCASE=$g python3 -u ksp_core_d2.py gen 0 1; done; done` | `.` |
| P141 | Prop 141 ((D) for the 24 U parts, j and T even) [draft 134] | full | 3 | `O=out/k3bfin_bad4_eveneven_cpl.pkl; for c in "LVL=0 CASEE=A GMIN=X0" "LVL=0 CASEE=A GMIN=bg" "LVL=0 CASEE=B GMIN=X0" "LVL=0 CASEE=B GMIN=bg" "CASEE=A GMIN=X0" "CASEE=A GMIN=Abg BMIN2=1" "CASEE=B GMIN=X0 BPAR=1" "CASEE=B GMIN=bg BPAR=R1" "CASEE=B GMIN=bg BPAR=R2 KJ=1"; do for g in i ii; do echo "== $c GCASE=$g"; env $c GCASE=$g ROWS=coupled QQ=1 ONLY=$O JPAR=even TPAR=even python3 -u ksp_core_d3.py gen 0 1; done; done` | `.` |
| L142 | Lemma 142 (exact-integer check of every step; 160,000 prefixes) [draft 135] | quick | 20 | `python3 diag_d/lemC_proof.py` | `all assertions passed on 160000 prefix/c pairs` |
