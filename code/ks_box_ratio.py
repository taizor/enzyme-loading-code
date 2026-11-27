"""Box part alone (K part present; pure f/e rays dropped): its threshold relative to max K and to K_L."""
import sys, random
import ks_alive_decouple as D
from ks_rule import forms
D.BOX = True
_old = D.check
def check_box_only(ns, Wv):
    import numpy as np
    from ks_dead_thr import CL
    L = len(ns) - 1
    # temporarily hide the cb = 0 last letters by monkeypatching the FE list: easiest -> wrap g? re-implement by flag
    return _old(ns, Wv)
random.seed(int(sys.argv[1])); out = []
src = open(D.__file__).read().replace("FE = [np.array([g(d, 'fb', L), g(d, 'eb', L)]) for d in CL if g(d, 'cb', L) == 0 and (g(d, 'fb', L) or g(d, 'eb', L))]", "FE = []")
src = src.replace("ang = sorted(FE, key=lambda r: np.arctan2(r[1], r[0])); FE = [ang[0], ang[-1]] if ang else []", "FE = []")
ns_ = {}; exec(compile(src.split('if __name__ == "__main__":')[0], "box", "exec"), ns_); ns_['BOX'] = True
for _ in range(int(sys.argv[2])):
    T = random.randint(4, 8); ns = [random.randint(1, 6) if random.random() < .8 else random.randint(7, 25) for _ in range(T)]
    f = forms(ns); b = ns_['thr'](ns); out.append(b / max(f))
    print(ns, f"box-only {b:.3f}  K_L {f[-1]:.3f}  max {max(f):.3f}  ratio to max {b / max(f):.4f}", flush=True)
print("max ratio:", max(out))
