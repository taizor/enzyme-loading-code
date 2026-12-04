# The cases that Bj leaves: the same case ids for every length of the lower word (v2.13, Priority 7)

Status: observation on the certificates (exact set equality of case ids); not yet a lemma.

P145 (S1 of >= 3 tiers), P146a (two tiers) and P146b_top (one tier) have the same tails (lib/core_t.tails_t, U-part digest
equal) and the same mirror representatives; a case is (U-part index in the sorted list, similarity). Comparing the sets of
cases that are not settled by Bj (the `region` maps of certificates/core_t1.json, core_a1.json, core_bt1.json):

| class | P145 | P146a | P146b_top | equal as sets |
|---|---|---|---|---|
| (odd, odd) | 372 | - | 372 | yes |
| (odd, even) | 315 | 315 | - | yes |
| (even, odd) | 396 | 396 | - | yes |
| (even, even) | 606 | - | 606 | yes |

Moreover (odd, odd) is a subset of (even, even) (372 of 606), and (odd, odd) and (odd, even) share 288 cases. In U parts
(one per mirror pair) the classes leave 210, 390, 162 and 216, which are the archive's numbers for P145 and P146b_top. By
letter, the failing U parts are mostly those of the X letters (21-74 of 300 per letter and class) and few of C1 (6-16 of
1,436) and FC (12-32 of 774). P146b_j1 (other tails) leaves 372 and 606 cases as well.

Consequence and next step: the Bj test fails or passes on a U part independently of the lower word, which suggests a single
classification lemma (a sign condition on the U part, uniform in the similarity of S1) that would replace the Bj/BL1x/Bj1x
cascades of P145-P146 by one test per U part and parity class. Not attempted in v2.13; the exact sets are in the
certificates.
