"""Stage 2 of casc_assign_safe3.py on a given list of open values only (e.g. the leftovers of an earlier run), with an
extended pool of lower bounds.  Usage: casc_assign_safe3_rest.py T formulas.pkl hullV.pkl scan.pkl NP open.pkl [extra ...]"""
import sys, pickle, time
OPEN = sys.argv[6]; sys.argv = sys.argv[:6] + sys.argv[7:]
exec(open("casc_assign_safe3.py").read().split("if __name__")[0])
if __name__ == "__main__":
    left = pickle.load(open(OPEN, "rb"))["rest"]; t0 = time.time(); cnt = {}; rest = []
    print(f"{len(left)} open values", flush=True)
    with Pool(NP) as pool:
        for k, r in pool.imap_unordered(slow, left, chunksize=1):
            cnt[r] = cnt.get(r, 0) + 1
            if r is None: rest.append(k)
            print(cnt, f"{time.time()-t0:.0f}s", flush=True)
    print("result:", cnt)
    for k in rest[:10]: print("  OPEN:", str(sp.factor(sp.sympify(k, locals=loc)))[:240])
    pickle.dump(dict(rest=rest), open(OPEN.replace(".pkl", "_b.pkl"), "wb"))
