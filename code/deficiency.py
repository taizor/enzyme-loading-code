import json, glob, numpy as np, networkx as nx
from crn import random_crn
from autocore import has_autocatalysis

def deficiency(nu_p, nu_m):
    S = nu_m - nu_p
    cpx = {}; edges = []
    for r in range(S.shape[1]):
        a = tuple(nu_p[:, r]); b = tuple(nu_m[:, r])
        for c in (a, b): cpx.setdefault(c, len(cpx))
        edges.append((cpx[a], cpx[b]))
    G = nx.Graph(); G.add_nodes_from(range(len(cpx))); G.add_edges_from(edges)
    return len(cpx) - nx.number_connected_components(G) - np.linalg.matrix_rank(S)

if __name__ == '__main__':
    forb = [f for fn in glob.glob('forbidden_*.json') for f in json.load(open(fn))]
    print("forbidden cases:", len(forb), " deficiencies:", sorted(deficiency(np.array(f['nu_p']), np.array(f['nu_m'])) for f in forb),
          " autocatalytic:", sum(f['autocat'] for f in forb))
    rng = np.random.default_rng(9); tab = {}
    n = 0
    while n < 4000:
        Sp = int(rng.integers(3, 6)); R = int(rng.integers(Sp, Sp + 3))
        crn = random_crn(rng, Sp, R, open_prob=0.0)
        if crn is None or crn.L.shape[0] < 1: continue
        n += 1
        key = ("autocat" if has_autocatalysis(crn.nu_p, crn.nu_m) else "no-autocat", "δ=0" if deficiency(crn.nu_p, crn.nu_m) == 0 else "δ≥1")
        tab[key] = tab.get(key, 0) + 1
    print("random closed CRNs (the sampled class):", {f"{k[0]},{k[1]}": v for k, v in sorted(tab.items())})
