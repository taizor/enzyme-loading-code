# Release check of 30 November 2026 (morning): stricter cascade drivers

- `driver_negative_tests.log`: the row `DRV_neg`, 8 of 8 PASS (merge refuses empty, short and foreign records; a cascade
  driver stops at a failing step; the chunk runner reruns a chunk whose log ends with failures and skips a clean one).
- `d1bfin_eveneven_3_200.log`, `t1bfin_oddodd_5_200.log`: one small chunk (1/200) of the cascades of Propositions 144
  and 145 run with the drivers of this version (`set -eo pipefail`, two similarity entries required), to confirm that
  the stricter drivers run the real cascades unchanged: 28 and 50 U parts, the domains Bj, Bj1x / BL1x, K3 and Mix all
  reached, no failure.
- `DRV_neg.log`: the same negative tests run by the driver (`reproduce.py`), 8 of 8 PASS.
- `S5_sens_thermo.log`: the row `S5_sens_thermo`, numerical sensitivity of the thermodynamically consistent switch with
  every cycle affinity kept after the perturbation: 170, 137 and 102 of 200 samples at 5, 10 and 20 %. PASS.
