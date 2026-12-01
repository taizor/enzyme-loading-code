"""B6: benchmark of three ways to certify the modules of Theorem 7 (Phase B).

    python3 review/benchmarks/bench_modules.py [--suite LABEL,LABEL]   (writes review/benchmarks/BENCHMARKS.json)

A  exact_suite.py (code/, the original method): the (-1)^r e_r prod x polynomial expanded in the one-way fluxes, the
   loading substitution, and every flux-direction pattern with its rates expanded in conformal flux rays; measured here
   (in a fresh copy of code/, one child process per label, CPU time and peak memory) for the labels given, and taken
   from the original logs (reference_logs/original_runs/working_runs/suite_*.log, wall seconds) for all labels.
B  the kernel determinant (review/lib/modkernel.py): laws, kernel, kappa identity and the k x k determinant in (v, alpha).
C  the vertex check: every coefficient of B at every vertex of the effective-flux polytopes times the alpha cube.
"""
import json, os, re, resource, shutil, subprocess, sys, tempfile, time
HERE = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(HERE, 'review', 'lib'))

LABELS = {'1site/none': '1site/standalone', '1site/K': '1site/clamped', '2site/none': '2site/standalone',
          '2site/K': '2site/clamped', '3site/none': '3site/standalone', '3site/K': '3site/clamped'}


def log_times():
    out = {}
    for f in ('suite_small.log', 'suite_convdual.log'):
        cur = None
        for l in open(os.path.join(HERE, 'reference_logs', 'original_runs', 'working_runs', f)):
            m = re.match(r'^(\S+): W = .*?(\d+) core terms, rank (\d+), (\d+) patterns \((\d+)s\)', l)
            if m:
                cur = m.group(1); out[cur] = dict(core_terms=int(m.group(2)), patterns=int(m.group(4)), seconds=int(m.group(5)), monomials=0)
                continue
            m = re.match(r'\s+sigma .*: (\d+) (?:nonzero )?monomials.*\((\d+)s\)', l)
            if m and cur:
                out[cur]['seconds'] += int(m.group(2)); out[cur]['monomials'] += int(m.group(1))
    return out


def run_suite(labels):
    res = {}
    T = tempfile.mkdtemp()
    try:
        w = os.path.join(T, 'code')
        shutil.copytree(os.path.join(HERE, 'code'), w)
        for lab in labels:
            code = ('import resource, subprocess, sys, time; t = time.time(); '
                    f'p = subprocess.run([sys.executable, "exact_suite.py", "{lab}"], capture_output=True, text=True); '
                    'r = resource.getrusage(resource.RUSAGE_CHILDREN); '
                    'print(p.returncode, r.ru_utime + r.ru_stime, r.ru_maxrss, time.time() - t); print(p.stdout[-400:])')
            p = subprocess.run([sys.executable, '-c', code], cwd=w, capture_output=True, text=True, timeout=3600)
            first, _, rest = p.stdout.partition('\n')
            rc, cpu, rss, wall = first.split()
            m = re.search(r'== \S+: (CERTIFIED|FAILED) \((\d+) wrong-signed of (\d+)', rest)
            res[lab] = dict(exit=int(rc), cpu_s=round(float(cpu), 1), peak_rss_MB=round(int(rss) / 1024, 1), wall_s=round(float(wall), 1),
                            verdict=m.group(1) if m else None, monomials=int(m.group(3)) if m else None)
            print('A', lab, res[lab], flush=True)
    finally:
        shutil.rmtree(T)
    return res


def run_kernel():
    from modkernel import Module, MODULES, MODES, WEIGHT, kernel_polynomial, vertices, evaluate
    import sympy as sp
    out = {}
    for name in MODULES:
        for cl in MODES[name]:
            key = f'{name}/{"".join(cl) or "none"}'
            r0 = resource.getrusage(resource.RUSAGE_SELF)
            t0 = time.process_time()
            M = Module(name, cl)
            co = kernel_polynomial(M, WEIGHT[name])
            tB = time.process_time() - t0
            V = vertices(M)
            t1 = time.process_time()
            ok = all(min(evaluate(d, p) for p in V) >= 0 for d in co.values())
            tC = time.process_time() - t1
            terms = sum(len(d) for d in co.values())
            out[key] = dict(k=M.k, species=M.N, parameters=len(M.pvars), vertices=len(V), coefficients=len(co),
                            parameter_terms=terms, evaluations=len(V) * terms, B_cpu_s=round(tB, 2), C_cpu_s=round(tC, 2),
                            certified=ok, peak_rss_MB=round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024, 1))
            print('B/C', key, out[key], flush=True)
    return out


if __name__ == '__main__':
    labels = sys.argv[sys.argv.index('--suite') + 1].split(',') if '--suite' in sys.argv else []
    p = os.path.join(HERE, 'review', 'benchmarks', 'BENCHMARKS.json')
    old = json.load(open(p)).get('A_measured', {}) if os.path.exists(p) else {}   # measurements of earlier calls are kept
    old.update(run_suite(labels))
    data = dict(machine=os.uname().machine, python=sys.version.split()[0], cpu_count=os.cpu_count(),
                A_logs=log_times(), A_measured=old, BC=run_kernel())
    json.dump(data, open(p, 'w'), indent=1)
    print('written', p)
