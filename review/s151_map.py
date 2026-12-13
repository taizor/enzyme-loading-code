"""v2.13: the remaining proof map of Theorem S151 (Priority E), generated from STATEMENTS.tsv, OBLIGATIONS.tsv and
PREMISE_IDS.tsv (run review/ledger.py first). Writes review/S151_MAP.tsv and prints the count of open items.

    python3 review/s151_map.py
"""
import csv, os
R_ = os.path.dirname(os.path.abspath(__file__))
st = {r['statement']: r for r in csv.DictReader(open(os.path.join(R_, 'STATEMENTS.tsv')), delimiter='\t')}
ob = {r['obligation']: r for r in csv.DictReader(open(os.path.join(R_, 'OBLIGATIONS.tsv')), delimiter='\t')}
COMP = [   # (component of Theorem S151, statements)
    ('H1: sub-path monotonicity', ['Proposition S58', 'Proposition S59', 'Proposition S60', 'Theorem S151']),
    ('H2: S88', ['Theorem S88']),
    ('H2: S90-S92', ['Proposition S90', 'Proposition S91', 'Proposition S92']),
    ('H2: S98', ['Theorem S98']),
    ('H2: S135 (words rising once at 1 <= j <= L - 3)', ['Lemma S125', 'Lemma S126', 'Lemma S127', 'Lemma S128', 'Lemma S130',
                                                         'Proposition S131', 'Proposition S132', 'Lemma S133', 'Proposition S134',
                                                         'Proposition S121', 'Proposition S122', 'Proposition S123', 'Proposition S124', 'Corollary S135']),
    ('H2: S137, S139', ['Lemma S136', 'Proposition S137', 'Lemma S138', 'Proposition S139']),
    # v2.25: the statements that the proof of Theorem S149 combines (Lemmas S141, S143, S146, Propositions S142, S144, S145,
    # S147, S148) were missing from the map; their obligations are listed now (S149-CHAIN, notes/S151_MAP.md)
    ('H2: S140, S149', ['Proposition S140', 'Lemma S141', 'Proposition S142', 'Lemma S143', 'Proposition S144', 'Proposition S145',
                        'Lemma S146', 'Proposition S147', 'Proposition S148', 'Theorem S149']),
    ('H2: S150', ['Proposition S150']),
]
# v2.31: the classes of the fail-closed closure are read first, so that an obligation that is not independently verified but
# closed by an audited replacement is shown as such and not counted with the truly open ones
import importlib.util as _ilu
_spec = _ilu.spec_from_file_location('closure', os.path.join(os.path.dirname(os.path.abspath(__file__)), 'deps', 'closure.py'))
_cl = _ilu.module_from_spec(_spec); _spec.loader.exec_module(_cl)
_errs, _cls, _C = _cl.run(quiet=True)
rows = []
openc = 0
openu = set()
replu = set()
for comp, sts in COMP:
    for s in sts:
        r = st.get(s)
        if r is None:
            rows.append((comp, s, '-', 'statement not found', '-')); continue
        obs = [o.strip() for o in r['proof_obligations'].split(',') if o.strip() and o.strip() != '-']
        if not obs:
            rows.append((comp, s, '-', 'no computational obligation', r['proof'])); continue
        for o in obs:
            stt = ob[o]['status'].split()[0] if o in ob else 'not in OBLIGATIONS'
            if stt != 'INDEPENDENT_VERIFIED' and o in ob and ob[o]['role'] == 'needed':
                if _cls.get(o, ('',))[0] == 'REPLACED':
                    replu.add(o)
                    stt += '; closed by audited replacement (' + _cls[o][1] + ')'
                else:
                    openc += 1
                    openu.add(o)
            rows.append((comp, s, o, stt, r['proof']))

with open(os.path.join(R_, 'S151_MAP.tsv'), 'w') as f:
    f.write('component\tstatement\tobligation\tstatus\tproof\n')
    for r in rows:
        f.write('\t'.join(r) + '\n')
pre = list(csv.DictReader(open(os.path.join(R_, 'PREMISE_IDS.tsv')), delimiter='\t'))
openp = sorted({p['premise_id'] for p in pre if 'HAND PROOF' in p['status'] and 'PROVED' not in p['status'].split(';')[0]})
print(f'S151 map: {len(rows)} lines; not independently verified but closed by audited replacement: {sorted(replu)}; truly open computational obligations: {openc} dependency lines, {len(openu)} unique ids; premise ids still hand proofs: {openp}')
# v2.26 (Priority A): the authoritative open set comes from the fail-closed dependency closure (deps/closure.py) of Theorem
# S151 and Theorem 25, not from the fixed component list above; the list above is kept as a reading aid.
_req = sorted(o for o, v in _cls.items() if v[0] == 'REQUIRED-OPEN')
_miss = sorted(set(_req) - set(openu))
print(f'dependency closure: {"STRUCTURE CLOSED" if not _errs else "NOT CLOSED (" + str(len(_errs)) + " errors)"}; REQUIRED-OPEN {len(_req)}: {", ".join(_req)}')
if _miss:
    print(f'  required by the closure but missing from the component list: {", ".join(_miss)}')
