"""(explore, v2.28) T106: the first-family tails of the class rising at L - 1 (rise generator x last generator) and
their U parts, K and P rows; writes research/T106_MAP.json."""
import sys, json, gzip
sys.path.insert(0, 'lib')
import sympy as sp, core_d as K
db = K.load_db(); n, W = K.n, K.W
b, c = sp.symbols('b c', positive=True)
gc = json.load(open('certificates/generator_cones.json'))
cert = json.load(gzip.open('certificates/s88_cert.json.gz', 'rt'))
Rs = dict(K.rises(db, set(gc['types']['mid']['generators'])))
Cl = dict(K.last_cols(db, set(gc['types']['last']['generators'])))
kinds = {r['id']: sorted({'+'.join(sorted(k for k, cnt in vl if cnt)) for vl, ch in r['provenance']}) for t in ('mid', 'last') for r in db['types'][t]}
first = {(('C0+C1',), ('C0+FC',)), (('C0+FC',), ('C0+C1',))}
tails = {}
for ci, cvv in Cl.items():
    colv = sp.Matrix([sp.expand(e.subs(n, c)) for e in cvv])
    for rr, M in Rs.items():
        t = tuple((M.subs(n, b) * colv).applyfunc(sp.expand))
        if all(e == 0 for e in t):
            continue
        kp = (tuple(kinds[rr]), tuple(kinds[ci]))
        if kp not in first:
            continue
        key = '|'.join(map(str, t))
        tails.setdefault(key, {'gen': [], 'kinds': kp})['gen'].append([rr, ci])
out = []
for key, v in tails.items():
    t = key.split('|')
    uk = '|'.join(t[0:3])
    out.append(dict(tail=key, U=uk, K='|'.join(t[3:6]), P='|'.join([t[6], t[8], t[7]]), kinds=[list(x) for x in v['kinds']],
                    gens=v['gen'], u_mode=cert['u'].get(uk, {}).get('mode') if any(x != '0' for x in t[0:3]) else 'zero'))
json.dump(out, open('research/T106_MAP.json', 'w'), indent=0)
import collections
print(len(out), collections.Counter(o['u_mode'] for o in out), len({o['U'] for o in out}), len({o['U'] for o in out if o['u_mode'] == 'open'}))
