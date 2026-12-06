# explore/v222 (v2.22): the 48 coupled tails (exploration and certificate search; not verifiers)

1. coupled_tails.py: all products (no deduplication) whose U part is one of the 48 coupled U parts: 48 tails, one path each,
   mirror closed, single letter C0, K and P rows nonzero (178 s).
2. coupled_cert.py: alive certificates (K and P rows, both parities, 8 pieces): all 48 pass by plain coefficient tests on the
   base domain (E dominates). The first version also tried the dead bound (X' - 1 - [T odd]) M: fails at a = b = c = 1.
3. /tmp numerical checks (recorded in notes/COUPLED.md): the exact dead value has a margin >= 8 % of s_f at W*, the bound
   (X' - 1 - [T odd]) M fails by up to 24 %, the chain bound max_tau C_tau is essentially exact.
4. dead_cert.py: certificates for every stop tier (tau = 0 region, tau >= 1 region with parities of T and tau, both stop
   branches, both orders): all 48 U parts on the base domain, 14 min.
5. merge_cert.py: certificates/coupled_cert.json.gz.
6. dead_explore.py, diag_dead.py, dead_num.py, chain_num.py: the numerical checks of step 3 (paths in /tmp/w22).
