# Rerun of 2026-12-01 (release v2.1 code)

`python3 reproduce.py --only S5_switch,S5_cert,S5_thermo,S5_table,S5_sens,S5_sens_thermo,S5_sens_box,FIG,DRV_neg --work /tmp/rc1201`,
in a fresh working directory, with the scripts of release v2.1 (unchanged in v2.2, which adds this folder).
These are the rows whose scripts changed after release v1.1 (the MAPK switch, Fig. 6, the sensitivity tests
and the driver), together with the twelve build rows that reproduce.py always runs first.
Result: 21 passed, 0 failed (report.md). RELEASE_STAMP is the stamp the driver wrote for that code.
