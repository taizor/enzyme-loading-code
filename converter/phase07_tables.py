"""Phase 07: LETTER_DB_COVERAGE.tsv and GENERATOR_TAIL_ALIGNMENT.tsv (bookkeeping tables; the kernel results they cite
are EL.LGen.forward_coverage / reverse_coverage / gen_all and EL.Tails.U001_tail / batch44_tail).
usage: python3 -I phase07_tables.py <review dir> <repo dir>"""
import sys, os, json, re, itertools
R, REPO = sys.argv[1], sys.argv[2]
sys.path.insert(0, os.path.join(R, 'lib'))
import letters as L
db = json.load(open(os.path.join(R, 'research', 'TIER_LETTER_DATABASE.json')))
rows = ['tier_type\tletter_id\tindex\tgenerating_pairs\tfirst_monomial\tfirst_corners\tdb_to_generator\tgenerator_to_db\tlean']
summ = []
for t, typ in enumerate(('first', 'mid', 'last')):
    mons = L.monomials(typ)
    nz = sum(len(r['provenance']) for r in db['types'][typ])
    zm = sum(1 for vl in mons if not L.symbolic_letter(typ, vl)[0])
    summ.append(f'# {typ}: monomials {len(mons)}, symbolically zero {zm}, nonzero (monomial, corner) pairs {nz}, zero corners 0, stored letters {len(db["types"][typ])}')
    for i, r in enumerate(db['types'][typ]):
        vl, ch = r['provenance'][0]
        rows.append('\t'.join([typ, r['id'], str(i), str(len(r['provenance'])), ' '.join(f'{k}^{p}' for k, p in vl) or '1',
                               ' '.join('(' + ','.join(map(str, c)) + ')' for c in ch) or '-', 'PASS', 'PASS',
                               'EL.LGen.reverse_coverage / forward_coverage / letEq_sound']))
open(os.path.join(REPO, 'LETTER_DB_COVERAGE.tsv'), 'w').write('\n'.join(summ + rows) + '\n')
# tails
src = open(os.path.join(REPO, 'EnzymeLoadingLean', 'Tails.lean')).read()
hints = [tuple(map(int, p)) for p in re.findall(r'\((\d+), (\d+)\)', src.split('def tailHints')[1].split(']')[0])]
ids = ['U%03d' % k for k in list(range(1, 36)) + list(range(41, 51)) if k != 49]
assert len(hints) == 44 and len(ids) == 44
out = ['upart\trise_index\trise_letter\tlast_index\tlast_letter\tU_part_equal(kernel)\tlean']
for u, (i, j) in zip(ids, hints):
    out.append('\t'.join([u, str(i), db['types']['mid'][i]['id'], str(j), db['types']['last'][j]['id'], 'PASS',
                          'EL.Tails.U001_tail / U001_tail_eval' if u == 'U001' else 'EL.Tails.batch44_tail']))
out.append('# counts: rise generators 144 (EL.Tails.rise_count), last columns 33 (EL.Tails.lastcol_count): kernel PASS;')
out.append('# nonzero products 3792, distinct tails 2907, distinct nonzero U parts 1716 (+ the zero U part), distinct K rows 1178 = P rows (mirror): Python recomputation in Phase 07 (sympy, DB only), not in Lean')
open(os.path.join(REPO, 'GENERATOR_TAIL_ALIGNMENT.tsv'), 'w').write('\n'.join(out) + '\n')
print('ok', len(rows) - 1, len(out) - 3)
