"""Phase 19: import closure of a module of EnzymeLoadingLean (file count and size), optionally compared with the
logical dependency list of audit/LogicalDeps19.lean.
Usage: python3 converter/closure_stats.py <Module> [audit/logical_deps_S88.log]   (run from the repository root)"""
import re, os, sys
R = 'EnzymeLoadingLean/'
def imps(m): return re.findall(r'^import EnzymeLoadingLean\.(\S+)', open(R + m.replace('.', '/') + '.lean').read(), re.M)
def size(m): return os.path.getsize(R + m.replace('.', '/') + '.lean')
seen = set(); st = [sys.argv[1]]
while st:
    m = st.pop()
    if m in seen: continue
    seen.add(m); st += imps(m)
print('import closure of %s: %d files, %.2f MB' % (sys.argv[1], len(seen), sum(map(size, seen)) / 1e6))
if len(sys.argv) > 2:
    lg = set()
    for l in open(sys.argv[2]):
        mm = re.search(r'EnzymeLoadingLean\.(\S+) \d+', l)
        if mm: lg.add(mm.group(1))
    un = sorted(seen - lg)
    print('logically used: %d files, %.2f MB; imported but unused: %d files, %.2f MB' % (len(seen & lg), sum(map(size, seen & lg)) / 1e6, len(un), sum(map(size, un)) / 1e6))
    for m in un: print('  unused:', m, size(m))
