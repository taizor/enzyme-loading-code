"""v2.12 (Proposition S124): search the (C1) region of every representative case of one row and write its certificate.

    python3 review/generators/gen_v212_core_s1.py --row P146a | P146b_top | P146b_j1 [--workers 2]

The rows, cascades and region classes are those of lib/c1run.py; resumable from review/out/<cert>_partial.json."""
import os, sys
R_ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(R_, 'lib'))
import c1run

if __name__ == '__main__':
    c1run.generate(sys.argv[sys.argv.index('--row') + 1], R_, sys.argv[1:])
