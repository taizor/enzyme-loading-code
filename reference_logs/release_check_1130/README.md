# Rerun of 29-30 November 2026: Propositions 144 and 145, parity classes even/even and odd/odd

The archived logs of these four classes (`../original_runs/core/d1bfin_*`, `t1bfin_*`) came from an earlier version
of the drivers and ended with failing U parts. They were rerun with the drivers of this version
(`ksp_d1b_certify.sh`, `ksp_t1b_certify.sh`, and `ksp_k3b_merge.py` with its key and length checks), each class in
8 strided chunks (chunk i/8 takes the U parts i, i + 8, ...; the 8 chunks partition the U parts), driven by
`code/ksp_certify_classes.sh`, two classes at a time on two cores, from 19:20 on 29 November to 02:35 on 30 November.

| Proposition | class | chunks | U parts | cases | failing U parts | failing cases |
| --- | --- | --- | --- | --- | --- | --- |
| 144 (d1b) | even/even | 8 | 5,580 | 11,160 | 0 | 0 |
| 144 (d1b) | odd/odd | 8 | 5,580 | 11,160 | 0 | 0 |
| 145 (t1b) | even/even | 8 | 9,960 | 19,920 | 0 | 0 |
| 145 (t1b) | odd/odd | 8 | 9,960 | 19,920 | 0 | 0 |

In every chunk the merged count of U parts equals the count the core script enumerated for that chunk, and the merge
step reported equal key sets and entry counts. With the archived logs of the classes even/odd and odd/even
(`../original_runs/core/`), Propositions 144 and 145 are now supported in all four parity classes.

Also in this directory: `L6_split.log`, the row `L6_split` (Lemma 6, `compose_split_check.py`), PASS on 30 November.
