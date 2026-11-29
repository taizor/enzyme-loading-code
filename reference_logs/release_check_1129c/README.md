# Release check of 29 November 2026 (night): rows added or changed after the sixth audit

Run with the driver of this version in a working directory with all build rows rebuilt from scratch.

- `P9_scope`: `prop9_multisite.py`, an exact rational steady state of a 3-site cycle and a single cycle sharing their
  phosphatase, with loadings 1, 1/100, 1/250 and the wrong sign (Proposition 9 is stated for single-site cycles), and
  the same construction for two single cycles, with the stable sign. PASS.
- `L77`: `ksp_tcone_proof.py` now also reports the coefficients whose denominator vanishes at the corner n = 1, W = 1:
  none, for all three tier types. PASS.
- `S5_cert` (header of the script changed only): PASS.
- `S5_thermo`: the thermodynamically consistent variant of the MAPK switch (all five cycle affinities exactly equal),
  certified by the same script. PASS.
- `S5_sens`: numerical sensitivity of the switch, 200 random perturbations of the rate constants per level. PASS.

The acceptance patterns of the rows P140, P141, P143-P146b_j1 and P138 were tightened and tested against the archived
logs (`../release_check_1127/`, `../original_runs/core/`): they accept the logs of P140, P141, P143, P145(c2), P146 and
P138, reject the reviewer's negative example ("failing U parts 1") for every such row, and reject the archived logs of
P144 and P145, whose even/even and odd/odd classes were logged with an earlier driver (see the README of the archive).
