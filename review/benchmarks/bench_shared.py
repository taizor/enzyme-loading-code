"""B6 for v2.6: the shared-enzyme motifs, old method (stored logs) against the kernel reduction (measured here).

    python3 review/benchmarks/bench_shared.py    (writes review/benchmarks/BENCHMARKS_v2.6.json)
Old: wall seconds and monomial counts summed from the stored logs of the original programs (other machine, other day).
New: CPU seconds of this process (time.process_time) and peak memory, measured here, for (a) the kappa/kernel check of the
lemma's instance, (b) the determinant with W symbolic, (c) the vertex test with exact signs.
"""
import json, os, re, resource, sys, time
HERE = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(HERE, 'review', 'lib'))
from shared import CASES, network, F_W, coefficient_table, plan_for, certify_plan
from compose import ring, names_of, check_factorization_flint

LOGS = {'parallelP/none': [('reference_logs/release_check_1127/P9.log', 'parallelP')],
        'sibP/none': [('reference_logs/release_check_1127/P9.log', 'sibP')],
        'sharedPdd/E1': [('reference_logs/original_runs/working_runs/pdd_clamped_a.log', None),
                         ('reference_logs/original_runs/working_runs/pdd_clamped_b.log', None)],
        'sharedP31/none': [('reference_logs/original_runs/working_runs/p31_W7_a.log', None),
                           ('reference_logs/original_runs/working_runs/p31_W7_b.log', None)]}


def old(key):
    s = m = 0
    for f, label in LOGS.get(key, []):
        t = open(os.path.join(HERE, f)).read()
        if label:
            t = t[t.index(label + ':'):]
            nxt = re.search(r'\n(?!\s)(?!' + label + r')\S+: W = ', t)
            t = t[:nxt.start()] if nxt else t
        s += sum(int(x) for x in re.findall(r'\((\d+)s\)', t))
        m += sum(int(x) for x in re.findall(r': (\d+) (?:nonzero )?monomials', t))
    return dict(log_wall_s=s, monomials=m) if s else {}


out = {}
for name, cl, rule in CASES:
    key = f'{name}/{"".join(cl) or "none"}'
    N = network(name, cl); ctx = ring(names_of(N) + ['W'])
    t = time.process_time(); check_factorization_flint(N, ctx); ta = time.process_time() - t
    t = time.process_time(); tab, pn, cn = coefficient_table(N, F_W(N, ctx), ctx); tb = time.process_time() - t
    t = time.process_time(); res, *_ = certify_plan(N, tab, plan_for(name, N)); tc = time.process_time() - t
    out[key] = dict(old=old(key), new=dict(k=N.k, species=N.N, parameters=len(pn), coefficients=len(tab),
                    parameter_terms=sum(len(d) for d in tab.values()), boxes=len(res), vertex_points=sum(r['points'] for r in res),
                    kappa_check_cpu_s=round(ta, 2), determinant_cpu_s=round(tb, 2), vertex_test_cpu_s=round(tc, 2),
                    peak_rss_MB=round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024, 1)))
    print(key, out[key], flush=True)
json.dump(dict(machine=os.uname().machine, cpu_count=os.cpu_count(), python=sys.version.split()[0], cases=out),
          open(os.path.join(HERE, 'review', 'benchmarks', 'BENCHMARKS_v2.6.json'), 'w'), indent=1)
