#!/bin/bash
# v2.29 publication candidate: no-cache full verification in an isolated tree (git archive 007a310)
cd /tmp/v229nc/tree
export PYTHONDONTWRITEBYTECODE=1
s=$(date +%s); python3 review/verify.py --certificates --mode full > /tmp/v229nc/full.log 2>&1; rc=$?
echo "FULL EXIT $rc SECONDS $(( $(date +%s) - s ))" >> /tmp/v229nc/full.log
