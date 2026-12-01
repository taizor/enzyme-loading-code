#!/usr/bin/env python3
"""Re-run the computer checks of the manuscript and compare them with the expected output.

    python3 reproduce.py                    # tier "quick" (about 3.5 h on one core)
    python3 reproduce.py --tier standard    # every check that takes less than about 30 min
    python3 reproduce.py --tier full        # everything (see README for the total time)
    python3 reproduce.py --only P166,P167   # selected checks (the build steps are always run first)
    python3 reproduce.py --list             # print the table of checks and exit

The checks are listed in checks.tsv, in the order in which they must run. Each row gives an id, the results
of the manuscript it supports, a tier, an estimated time, the shell command, and a regular expression that
the output must match. Build rows (tier "build") regenerate the intermediate data files that later checks read.

The scripts are copied from code/ into a fresh working directory (default work/), so the repository itself
is never modified. Logs go to <work>/logs/<id>.log, each ending with a line "#@ end exit=... verdict=... seconds=... stamp=..." (the
exit status, the verdict, the time and the RELEASE_STAMP), and a summary to <work>/report.md. If the working directory
already exists the driver stops, so that no file of an earlier run is reused; --reuse allows it explicitly (for
resuming a long run of the tier full), and only if the directory was made from the same version of the archive
(the file RELEASE_STAMP, a SHA-256 over checks.tsv, code/ and data/). Each row may run for the larger of 6 h and three
times its estimate in checks.tsv (--timeout sets one limit for all rows). Each command runs under bash -e -o pipefail: a failing command inside a
loop or a pipe fails the row, and so does a nonzero exit status of the row.
"""
import hashlib, argparse, csv, os, re, shutil, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
TIERS = {"quick": 0, "standard": 1, "full": 2}


def load():
    rows = []
    with open(os.path.join(HERE, "checks.tsv"), newline="") as f:
        for r in csv.DictReader((l for l in f if not l.startswith("#")), delimiter="\t"):
            r = {k: (v or "").strip() for k, v in r.items()}
            r["needs"] = [x for x in r.get("needs", "").split(",") if x]
            rows.append(r)
    weak = [r["id"] for r in rows if not expect_strong(r["expect"])]
    if weak:
        sys.exit(f"checks.tsv: the pattern of {', '.join(weak)} names no verdict line")
    return rows


def release_stamp():
    """SHA-256 over checks.tsv and every file of code/ and data/: identifies the version of the archive."""
    h = hashlib.sha256()
    files = [os.path.join(HERE, "checks.tsv")]
    for top in ("code", "data"):
        for root, dirs, names in os.walk(os.path.join(HERE, top)):
            dirs[:] = sorted(d for d in dirs if d != "__pycache__")
            files += [os.path.join(root, n) for n in sorted(names) if not n.endswith(".pyc")]
    for fn in files:
        h.update(os.path.relpath(fn, HERE).encode() + b"\0")
        with open(fn, "rb") as f:
            h.update(hashlib.sha256(f.read()).digest())
    return h.hexdigest()


def prepare(work, reuse=False):
    stamp = release_stamp()
    sfile = os.path.join(work, "RELEASE_STAMP")
    if os.path.exists(work):
        if not reuse:
            sys.exit(f"working directory {work} exists; remove it, choose another with --work, or pass --reuse "
                     "to resume in it (files of the earlier run are then reused)")
        old = open(sfile).read().strip() if os.path.exists(sfile) else None
        if old != stamp:
            sys.exit(f"working directory {work} was not made from this version of the archive (RELEASE_STAMP "
                     f"{'missing' if old is None else 'differs'}); start a fresh one")
        print(f"reusing {work}: intermediate files of the earlier run are kept (same archive version)")
    else:
        shutil.copytree(os.path.join(HERE, "code"), work)
        data = os.path.join(HERE, "data")
        for name in sorted(os.listdir(data)) if os.path.isdir(data) else []:
            src = os.path.join(data, name)
            if os.path.isdir(src): shutil.copytree(src, os.path.join(work, name))
            else: shutil.copy2(src, work)
        with open(sfile, "w") as f:
            f.write(stamp + "\n")
    os.makedirs(os.path.join(work, "logs"), exist_ok=True)


def run(row, work, timeout):
    log = os.path.join(work, "logs", row["id"] + ".log")
    t0 = time.time()
    with open(log, "w") as f:
        f.write(f"$ {row['command']}\n")
        f.flush()
        env = dict(os.environ, PYTHONUNBUFFERED="1", OUT=os.path.join(os.path.abspath(work), "out"))
        os.makedirs(env["OUT"], exist_ok=True)
        try:
            p = subprocess.run(["bash", "-e", "-o", "pipefail", "-c", row["command"]], cwd=work, stdout=f, stderr=subprocess.STDOUT,
                               env=env, timeout=timeout)
            code = p.returncode
        except subprocess.TimeoutExpired:
            code = "timeout"
    dt = time.time() - t0
    text = open(log, errors="replace").read().split("\n", 1)[-1]   # the output only, not the command line
    ok = code == 0 and expect_ok(row["expect"], text)
    stamp = open(os.path.join(work, "RELEASE_STAMP")).read().strip() if os.path.exists(os.path.join(work, "RELEASE_STAMP")) else "none"
    with open(log, "a") as f:   # the end record: review/ledger.py credits a log only with "exit=0" and "verdict=PASS"
        f.write(f"{'' if text.endswith(chr(10)) or not text else chr(10)}#@ end exit={code} verdict={'PASS' if ok else 'FAIL'} "
                f"seconds={dt:.0f} stamp={stamp}\n")
    return ok, code, dt, log


def expect_strong(expect):
    """A pattern must name a verdict: at least one positive term with five or more literal characters (escaped
    characters count, regex syntax does not), so that a pattern such as '.' is refused."""
    def literal(t):
        return len(re.sub(r"[\[\](){}*+?.|^$]", "", re.sub(r"\\[sSdDwWbB]", "", re.sub(r"\\(.)", lambda m: "x" if m.group(1) not in "sSdDwWbB" else m.group(0), t))))
    return any(not t.startswith("!") and literal(t) >= 5 for t in expect.split(" && "))


def expect_ok(expect, text):
    """expect: terms joined by ' && '; a term is a regular expression that must occur in the output,
    or '!' followed by one that must not occur."""
    for term in expect.split(" && "):
        neg = term.startswith("!")
        hit = re.search(term[1:] if neg else term, text, re.M) is not None
        if hit == neg: return False
    return True


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--tier", default="quick", choices=list(TIERS))
    ap.add_argument("--only", default="", help="comma-separated ids")
    ap.add_argument("--work", default=os.path.join(HERE, "work"))
    ap.add_argument("--timeout", type=float, default=None,
                    help="seconds per row (default: the larger of 6 h and three times the row's estimate in checks.tsv)")
    ap.add_argument("--list", action="store_true")
    ap.add_argument("--keep-going", action="store_true", help="do not stop when a build step fails")
    ap.add_argument("--reuse", action="store_true", help="run in an existing working directory (resume)")
    a = ap.parse_args()
    rows = load()
    byid = {r["id"]: r for r in rows}
    if a.list:
        for r in rows:
            print(f"{r['id']:<14} {r['tier']:<9} {r['minutes']:>6}  {r['results']}")
        return
    if a.only:
        want, todo = set(), [x.strip() for x in a.only.split(",") if x.strip()]
        while todo:
            x = todo.pop()
            if x not in byid: sys.exit(f"unknown id {x}")
            if x not in want: want.add(x); todo += byid[x]["needs"]
        # the build rows are cheap (about 20 min together) and many scripts read several of their files: always include them
        want |= {r["id"] for r in rows if r["tier"] == "build"}
        sel = [r for r in rows if r["id"] in want]
    else:
        lim = TIERS[a.tier]
        want = {r["id"] for r in rows if r["tier"] == "build" or TIERS[r["tier"]] <= lim}
        todo = list(want)
        while todo:
            x = todo.pop()
            for y in byid[x]["needs"]:
                if y not in want: want.add(y); todo.append(y)
        sel = [r for r in rows if r["id"] in want]
    prepare(a.work, a.reuse)
    print(f"{len(sel)} rows; working directory {a.work}")
    res = []
    for r in sel:
        print(f"[{time.strftime('%H:%M:%S')}] {r['id']:<14} {r['results'][:50]:<50} ", end="", flush=True)
        lim = a.timeout if a.timeout is not None else max(6 * 3600, 3 * 60 * float(r["minutes"] or 0))
        ok, code, dt, log = run(r, a.work, lim)
        print(("PASS" if ok else f"FAIL (exit {code})") + f"  {dt/60:.1f} min", flush=True)
        res.append((r, ok, code, dt))
        if not ok and r["tier"] == "build" and not a.keep_going:
            print(f"build step {r['id']} failed; see {log}"); break
    with open(os.path.join(a.work, "report.md"), "w") as f:
        f.write("| id | results | verdict | minutes |\n|---|---|---|---|\n")
        for r, ok, code, dt in res:
            f.write(f"| {r['id']} | {r['results']} | {'PASS' if ok else 'FAIL'} | {dt/60:.1f} |\n")
    nf = sum(1 for _, ok, _, _ in res if not ok)
    print(f"\n{len(res) - nf} passed, {nf} failed; report: {os.path.join(a.work, 'report.md')}")
    sys.exit(1 if nf else 0)


if __name__ == "__main__":
    main()
