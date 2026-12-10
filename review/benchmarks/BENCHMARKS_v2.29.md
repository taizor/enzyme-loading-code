# Benchmarks v2.29 (2026-12-10/11, 2 cores, 8 GB)

| step | result | time |
|---|---|---|
| no-cache full run, 44 verifiers (release_check_v2.29/full.log) | 43 PASS + 1 killed by the memory limit, rerun alone: PASS | 19,405 s wall (5.39 h) |
| verify_composition.py alone; incremental completion | PASS; 44 of 44 | 67 s; 72 s |
| negative tests except five test_core_* (release_check_v2.29/tests/) | all damaged inputs rejected | about 1.4 h |
| journal/build.sh (four documents) | manuscript 43 pages, Online Resource 1 87 pages | about 3 min |
| audit/threshold_forms.py | 3,000 paths, 0 mismatches | under 1 min |
