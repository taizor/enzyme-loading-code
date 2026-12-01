# negative tests of verify_theorem18_hull.py (a table of data/ is damaged)
def _flip_formula(t):        # one universal formula changed: a coefficient 1 becomes -1
    lines = t.split('\n'); i = next(k for k, l in enumerate(lines) if l.rstrip('\r').endswith(',1') and k > 0)
    lines[i] = lines[i].rstrip('\r')[:-1] + '-1'; return '\n'.join(lines)
def _drop_vertex(t):         # one vertex value missing from the table
    lines = t.split('\n'); del lines[5]; return '\n'.join(lines)
def _neg_vertex(t):          # a vertex value replaced by a negative one
    lines = t.split('\n'); lines[3] = '"-(W + 1)",1,x'; return '\n'.join(lines)
TESTS += [('Theorem 18: a universal formula with a wrong sign', 'supp_S1_universal_formulas.csv', _flip_formula, 'verify_theorem18_hull.py', []),
          ('Theorem 18: a vertex value missing', 'supp_S2_hull_vertex_values.csv', _drop_vertex, 'verify_theorem18_hull.py', []),
          ('Theorem 18: a vertex value replaced', 'supp_S2_hull_vertex_values.csv', _neg_vertex, 'verify_theorem18_hull.py', [])]
