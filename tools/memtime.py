#!/usr/bin/env python3
"""Run a command; report wall time and peak RSS of the child processes (ru_maxrss, largest child)."""
import resource, subprocess, sys, time
t = time.time()
r = subprocess.run(sys.argv[1:])
u = resource.getrusage(resource.RUSAGE_CHILDREN)
print(f"[memtime] exit={r.returncode} wall={time.time()-t:.1f}s user={u.ru_utime:.1f}s sys={u.ru_stime:.1f}s maxrss={u.ru_maxrss/1024:.0f}MB", file=sys.stderr)
sys.exit(r.returncode)
