import sys, time; sys.path.insert(0,'lib')
import d1test as T, exitd as XD
from multiprocessing import Pool
def run(cf):
    t0=time.time()
    try:
        out,ch=T.tests(cf)
    except Exception as e:
        return (T.label(cf), 'ERR '+repr(e), 0)
    bad=[f'{k[0][5:]}{k[1]}' for k,v in out.items() if not any(XD.nonneg(p) for p in v.values())]
    return (T.label(cf), bad, round(time.time()-t0))
if __name__=='__main__':
    C=T.configs(); print(len(C),'configs',flush=True)
    sel=C if len(sys.argv)<2 else [c for c in C if all(f'{kv}' in T.label(c) for kv in sys.argv[1].split(','))]
    with Pool(2) as p:
        for r in p.imap_unordered(run, sel): print(*r, flush=True)
