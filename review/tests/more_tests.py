# negative tests of verify_theorem18.py: damaged tables of data/ and damaged certificates
def _lines(t): return t.split('\n')
def _csv_replace_id1_by_id0(t):      # the attack found in the external audit: row 1 becomes a copy of row 0 (id kept)
    L = _lines(t); r0 = L[1].split(',', 1)[1]; L[2] = '1,' + r0; return '\n'.join(L)
def _csv_flip_sign(t):
    L = _lines(t); i = next(k for k, l in enumerate(L) if k > 0 and l.rstrip('\r').endswith(',1'))
    L[i] = L[i].rstrip('\r')[:-1] + '-1'; return '\n'.join(L)
def _csv_drop_row(t):
    L = _lines(t); del L[7]; return '\n'.join(L)
def _csv_extra_row(t):
    L = _lines(t); L.insert(len(L) - 1 if L[-1] == '' else len(L), '120,[A]1 [B]1 [P:A]1 [P:B]1,W'); return '\n'.join(L)
def _csv_swap_ids(t):
    L = _lines(t); a, b = L[3].split(',', 1), L[4].split(',', 1); L[3], L[4] = a[0] + ',' + b[1], b[0] + ',' + a[1]
    L[3], L[4] = L[4], L[3]; return '\n'.join(L)
def _s2_drop(t):
    L = _lines(t); del L[5]; return '\n'.join(L)
def _s2_replace(t):
    L = _lines(t); L[3] = '"-(W + 1)",1,x'; return '\n'.join(L)
def _s2_wrong_ids(t):
    import csv, io
    rows = list(csv.reader(io.StringIO(t))); rows[10][1] = rows[10][1] + ' 119'
    o = io.StringIO(); csv.writer(o).writerows(rows); return o.getvalue()
def _cert_drop(c): del c['certificates'][4]
def _cert_dup_id(c): c['certificates'][5]['id'] = c['certificates'][4]['id']
def _cert_sigma(c):
    k = next(i for i, x in enumerate(c['certificates']) if x['kind'] == 'T'); c['certificates'][k]['sigma'] += ' + 1'
def _cert_negative(c):
    k = next(i for i, x in enumerate(c['certificates']) if x['kind'] == 'T')
    import sympy as sp
    L = {v: sp.Symbol(v) for v in ('N', 'M', 't', 's', 'W', 'n', 'm')}
    g = c['certificates'][k]
    g['sigma'] = str(sp.sympify(g['sigma'], locals=L) - 2 * sp.Symbol('t') * sp.Symbol('N') ** 5)
    g['target'] = str(sp.sympify(g['target'], locals=L) - 2 * (sp.Symbol('W') - sp.Symbol('m') * (sp.Symbol('n') + 2) + 1) * (sp.Symbol('n') - 1) ** 5)
def _cert_kind(c):
    k = next(i for i, x in enumerate(c['certificates']) if x['kind'] == 'S'); c['certificates'][k]['kind'] = 'T'
def _cert_C_u(c):
    k = next(i for i, x in enumerate(c['certificates']) if x['kind'] == 'C'); c['certificates'][k]['u_in_W'] += ' - 1'
def _cert_target(c):
    c['certificates'][0]['target'] = c['certificates'][1]['target']
V18 = 'verify_theorem18.py'
TESTS += [('T18: row 1 replaced by a copy of row 0 (audit attack)', 'supp_S1_universal_formulas.csv', _csv_replace_id1_by_id0, V18, []),
          ('T18: a formula with a wrong sign', 'supp_S1_universal_formulas.csv', _csv_flip_sign, V18, []),
          ('T18: a formula missing', 'supp_S1_universal_formulas.csv', _csv_drop_row, V18, []),
          ('T18: an extra formula', 'supp_S1_universal_formulas.csv', _csv_extra_row, V18, []),
          ('T18: two formulas exchanged between ids', 'supp_S1_universal_formulas.csv', _csv_swap_ids, V18, []),
          ('T18: a vertex value missing', 'supp_S2_hull_vertex_values.csv', _s2_drop, V18, []),
          ('T18: a vertex value replaced', 'supp_S2_hull_vertex_values.csv', _s2_replace, V18, []),
          ('T18: a wrong formula id for a vertex value', 'supp_S2_hull_vertex_values.csv', _s2_wrong_ids, V18, []),
          ('T18: a certificate missing', 'theorem18.json', _cert_drop, V18, []),
          ('T18: two certificates with one id', 'theorem18.json', _cert_dup_id, V18, []),
          ('T18: a certificate polynomial changed', 'theorem18.json', _cert_sigma, V18, []),
          ('T18: target and certificate changed together (negative term)', 'theorem18.json', _cert_negative, V18, []),
          ('T18: certificate kind changed', 'theorem18.json', _cert_kind, V18, []),
          ('T18: quotient of a c_rr certificate changed', 'theorem18.json', _cert_C_u, V18, []),
          ('T18: a certificate for the wrong target', 'theorem18.json', _cert_target, V18, [])]
