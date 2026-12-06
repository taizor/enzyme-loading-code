"""Merge the searches into certificates/coupled_cert.json.gz: {'tails': {key: {'paths', 'alive'}}, 'dead': {U key: {'tau0', 'tau1'}}}
usage: python3 explore/v222/merge_cert.py CT.pkl ALIVE.json.gz DEAD.json.gz OUT.json.gz"""
import sys, json, gzip, pickle
ct = pickle.load(open(sys.argv[1], 'rb'))
al = json.load(gzip.open(sys.argv[2], 'rt'))
de = json.load(gzip.open(sys.argv[3], 'rt'))
out = {'tails': {}, 'dead': de}
for t, paths in ct['tails'].items():
    key = '|'.join(str(e) for e in t)
    cv = al[key]
    assert cv.get('dom') == 0, key
    cc = {k: v for k, v in cv['cert'].items() if k != 'dead'}
    out['tails'][key] = {'paths': sorted([list(p) for p in paths]), 'alive': {'dom': 0, 'cert': cc}}
assert all('open' not in v['tau0'] and 'open' not in v['tau1'] for v in de.values())
with gzip.open(sys.argv[4], 'wt') as fh:
    json.dump(out, fh, sort_keys=True)
print(len(out['tails']), len(out['dead']))
