# Runs of 2026-12-01 afternoon (code of release v2.3)

- `only/`: `python3 review/verify.py --only S5_table,L88,L160,L163a,C157_b4,C157_charts,C157_cover` (with the
  build and needed rows C157_d1, C157_d1bnb): the rows whose scripts now load the leading part of another
  script through `code/prefix_loader.py`; 12 rows passed. The logs record the SHA-256 of each loaded part.
- `main/`: `python3 review/verify.py --main`: 16 rows passed (about 65 min with two jobs on two cores).
- `smoke/`: `python3 review/verify.py --smoke`: 12 rows passed (2 min).
Each in a fresh working directory.
