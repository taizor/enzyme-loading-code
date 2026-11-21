"""Branch and bound over region splits for ksp_transG.py.
usage: python3 ksp_bnb.py "<base env>" VAR1,VAR2,... [maxdepth]  (env CHARTS="SCH=1;SCH=2;SCH=3" optional top-level charts)
A node is a SUBS string; if the test fails, the next variable is split into  V==k  and  V=+(k+1)  (k = current lower bound).
Log lines: PASS/FAIL <env>.  Exit status 0 iff every leaf passes."""
import os, sys, subprocess, shlex
base = sys.argv[1]; VARS = sys.argv[2].split(","); MAXD = int(sys.argv[3]) if len(sys.argv) > 3 else 6
charts = [c for c in os.environ.get("CHARTS", "").split(";") if c] or [""]
def run(env_s):
    env = dict(os.environ); env.pop("CHARTS", None)
    for kv in shlex.split(env_s): k, v = kv.split("=", 1); env[k] = v
    out = subprocess.run([sys.executable, "-u", "ksp_transG.py"], env=env, capture_output=True, text=True).stdout
    return "failing on every domain: 0 []" in out
def node(chart, subs, lows, depth, vi):
    env_s = base + (" " + chart if chart else "") + (" SUBS=" + ",".join(subs) if subs else "")
    if run(env_s): print("PASS", env_s, flush=True); return True
    if depth >= MAXD: print("FAIL", env_s, flush=True); return False
    for k in range(len(VARS)):
        v = VARS[(vi + k) % len(VARS)]
        if any(s_.startswith(v + "==") for s_ in subs): continue
        lo = lows.get(v, 0); rest = [s_ for s_ in subs if not s_.startswith(v + "=")]
        a = node(chart, rest + [f"{v}=={lo}"], lows, depth + 1, (vi + k + 1) % len(VARS))
        b = node(chart, rest + [f"{v}=+{lo + 1}"], {**lows, v: lo + 1}, depth + 1, (vi + k + 1) % len(VARS))
        return a and b
    print("FAIL", env_s, flush=True); return False
ok = all([node(c, [], {}, 0, 0) for c in charts])
print("RESULT", "ALL PASS" if ok else "SOME FAIL", flush=True); sys.exit(0 if ok else 1)
