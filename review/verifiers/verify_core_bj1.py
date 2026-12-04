"""Independent verifier for P146b_j1 / Proposition S124(b):j=L-3,twelve letters on tier j+1,one-tier word above; classes (odd,odd),(even,even); cascade Bj,Bj1x,BL1x (v2.12).

    python3 review/verifiers/verify_core_bj1.py [--workers 2] [--only SETUP,<classes>] [--reps a:b]

Reads research/TIER_LETTER_DATABASE.json, certificates/generator_cones.json, certificates/core_bj1.json and lib/ (core_d,
core_t, short, c1, c1t, c1run, letters, exact); nothing under code/, no pickles, no floating point. The checks are those of
lib/c1run.verify: SETUP (U parts rebuilt from the letter database, mirror pairs without fixed points, one representative per
pair, the certificate's row, digest, representatives, classes and cascade, similarities exchanged by V1 <-> V2, region
facts), then every representative case at both similarities in its certified region (Bj unless listed).
Premises: notes/P146_SHORT.md. Writes review/out/ledger_core_bj1.json when all sections run.
"""
import os, sys
R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(R_, 'lib'))
import c1run

c1run.verify('P146b_j1', R_, sys.argv[1:])
