# review/explore: search scripts (not part of any proof)

These scripts were used during the working sessions to search for certificates, routes and counterexamples. Their
results enter the proofs only through certificates that the verifiers in `review/verifiers/` check exactly.
Several of them read intermediate files of those sessions (paths under `/tmp/w/`) that are not archived, so they are
kept as a record and are not expected to run from the archive. The generators in `review/generators/` take the folder
of the original scripts as an argument (the default path is that of the working session).
