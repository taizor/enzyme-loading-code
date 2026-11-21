"""Runs ksp_transG.py on every line of one or more case lists (Propositions 146, 147 and 149) and reports the verdicts.

Usage (from the directory that holds ksp_transG.py):
    python3 diag_d/run_lists.py [-j N] LIST[:LOGDIR[:EXTRA]] ...
Each LIST is a file in diag_d/ with one configuration per line (environment assignments for ksp_transG.py).
Line i is run with the environment of the line followed by EXTRA, and its output goes to diag_d/LOGDIR/i.log.
EXTRA may be the word d1, which stands for the settings of the non-exit letters of kind (d) (Proposition 149):
    T even: TEV=i KIND=d D1=1 KEXACT=1 DSUB=a LASTX=1      T odd: KIND=d D1=1 KEXACT=1 DSUB=a
with DOMS = B0,Bf,Blast,Bj (+ Bj1 for PARAM=II, + Bh when the prefix tier h is exposed, PREH=1).
A run passes when its last line reports 'failing on every domain: 0 []'.
Lists may contain lines that fail on purpose (the base configurations that the split lines then cover);
diag_d/audit_cover_sem2.py checks that the passing lines cover every case.
"""
import os, sys, subprocess, shlex
from concurrent.futures import ThreadPoolExecutor

PASS = "failing on every domain: 0 []"


def d1_extra(line):
    kv = dict(t.split("=", 1) for t in line.split())
    ex = "TEV=i KIND=d D1=1 KEXACT=1 DSUB=a LASTX=1" if kv.get("TPAR") == "even" else "KIND=d D1=1 KEXACT=1 DSUB=a"
    doms = ["B0", "Bf", "Blast", "Bj"] + (["Bj1"] if kv.get("PARAM") == "II" else []) + (["Bh"] if kv.get("PREH") else [])
    return ex + " DOMS=" + ",".join(doms)


def run_one(args):
    line, extra, log = args
    env = dict(os.environ)
    for kv in shlex.split(line + " " + (d1_extra(line) if extra == "d1" else extra)):
        k, v = kv.split("=", 1); env[k] = v
    with open(log, "w") as f:
        subprocess.run([sys.executable, "-u", "ksp_transG.py"], env=env, stdout=f, stderr=subprocess.STDOUT)
    return PASS in open(log).read()


def main():
    a = sys.argv[1:]; jobs = 2
    if a[:1] == ["-j"]: jobs = int(a[1]); a = a[2:]
    total = {"runs": 0, "pass": 0}
    for spec in a:
        parts = spec.split(":", 2)
        lst = parts[0]; logdir = parts[1] if len(parts) > 1 else os.path.splitext(os.path.basename(lst))[0] + "_logs"
        extra = parts[2] if len(parts) > 2 else ""
        path = lst if os.path.exists(lst) else os.path.join("diag_d", lst)
        lines = open(path).read().split("\n")
        out = os.path.join("diag_d", logdir); os.makedirs(out, exist_ok=True)
        todo = [(l, extra, os.path.join(out, f"{i}.log")) for i, l in enumerate(lines, 1) if l.strip()]
        with ThreadPoolExecutor(jobs) as ex: res = list(ex.map(run_one, todo))
        print(f"{os.path.basename(path)}: {len(res)} runs, {sum(res)} pass, {len(res) - sum(res)} do not pass (logs diag_d/{logdir})", flush=True)
        total["runs"] += len(res); total["pass"] += sum(res)
    print(f"TOTAL: {total['runs']} runs, {total['pass']} pass")


if __name__ == "__main__":
    main()
