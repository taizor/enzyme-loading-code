"""All items of (A_T), (B_T), (C_T) with ALL their dominators (words, or 'Q_T'); greedy set cover.  Usage: c19_cover.py T"""
import os, sys
src = open("c19_reduced.py").read()
# collect dominators instead of first hit
src = src.replace('''def below_word(F):
    for pos, j in enumerate(ORDER):
        if nonneg(KW[j] - F): ORDER.insert(0, ORDER.pop(pos)); return j
    return None''', '''ITEMS = []
def below_word(F):
    d = frozenset(" ".join(WS[j]) for j in range(len(WS)) if nonneg(KW[j] - F)); ITEMS.append(d)
    return 0 if d else None''')
src = src.replace('''def quad_ok(Q):   # Q monic quadratic in t (= W); dominated by a word, or by Q_T
    for pos, j in enumerate(ORDER):
        if nonneg(subW(Q, KW[j] + tt)): ORDER.insert(0, ORDER.pop(pos)); return "word"''', '''def quad_ok(Q):
    d = set(" ".join(WS[j]) for j in range(len(WS)) if nonneg(subW(Q, KW[j] + tt)))
    if T % 2 == 0:
        D = Q - QT
        if max((e[T] for e in D.to_dict()), default=0) <= 1 and nonneg(subW(D, Krev + tt)): d.add("Q_T")
    ITEMS.append(frozenset(d)); return "word" if d else None''')
src += '''
items = [s for s in ITEMS]
chosen = []
left = list(items)
while left:
    cnt = {}
    for s in left:
        for w in s: cnt[w] = cnt.get(w, 0) + 1
    if not cnt: print("uncoverable", len(left)); break
    w = max(cnt, key=lambda k: cnt[k]); chosen.append((w, cnt[w])); left = [s for s in left if w not in s]
print("greedy cover:", chosen)
'''
open("c19_cover_run.py", "w").write(src)
