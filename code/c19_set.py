"""Run c19_reduced with a restricted word list (env WORDSET: python expression in T giving a list of word tuples), and
report which words are used.  Usage: WORDSET='...' c19_set.py T"""
import os, sys, runpy
src = open("c19_reduced.py").read()
src = src.replace("WS = words(T); KW = [K(w) for w in WS]; ORDER = list(range(len(WS)))",
 "WS = eval(os.environ['WORDSET'], {'T': T, 'words': words}); KW = [K(w) for w in WS]; ORDER = list(range(len(WS))); USED = {}")
src = src.replace("        if nonneg(KW[j] - F): ORDER.insert(0, ORDER.pop(pos)); return j",
 "        if nonneg(KW[j] - F): USED[WS[j]] = USED.get(WS[j], 0) + 1; ORDER.insert(0, ORDER.pop(pos)); return j")
src = src.replace('        if nonneg(subW(Q, KW[j] + tt)): ORDER.insert(0, ORDER.pop(pos)); return "word"',
 '        if nonneg(subW(Q, KW[j] + tt)): USED[WS[j]] = USED.get(WS[j], 0) + 1; ORDER.insert(0, ORDER.pop(pos)); return "word"')
src = "import os\n" + src + "\nprint('   used:', {' '.join(k): v for k, v in USED.items()})\n"
open("c19_set_run.py", "w").write(src)
