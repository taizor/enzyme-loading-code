#!/usr/bin/env python3
"""Phase 06 (A2, B, C6): the stored 20-state vertex letters of the exterior transfer and a few generator-cone
certificates, from the frozen v2.31 code ZIP (SHA-256 pinned), into Lean data.

  research/TIER_LETTER_DATABASE.json   79 first / 728 middle / 271 last letters, convention "ours" (= Lemma S52)
  certificates/generator_cones.json    the exact cone certificates (den * V = sum_i num_i * G_i)

States are numbered 0..19: 0 = 000000 (level 0), 1..9 = the level-1 states in the order of lib/core_d.L1
(1 = f = 001001, 2 = e1 = 001100, 3 = e2 = 001010, 4..6 = K = c, d1, d2, 7..9 = P = p, q1, q2), 10..18 = the level-2 states
of lib/core_d.L2, 19 = 111111 (level 3).  Bits: (k, p, u; z_k, z_p, pi) as in the database.
A polynomial term [deg_W, deg_n, c] is stored as the Nat  dn + 256 dW + 256^7 (2|c| + [c < 0])  (EL.S88.decodeTerm,
variable 0 = n, variable 1 = W).

usage:
  python3 -I converter/tierdb_to_lean.py ZIP gen  OUTDIR      # write TierDBData.lean, ConeCertData.lean
  python3 -I converter/tierdb_to_lean.py ZIP check OUTDIR     # compare existing files (exit 1 on mismatch)
Python transcription and alignment only; every mathematical statement about the data is proved in Lean.
"""
import hashlib, json, os, sys, zipfile

ZIP_SHA = 'f971dd7f27f26183d0b92a7ac18c83176671204114e9dcb2ccd90a4da271f202'
PRE = 'enzyme-loading-code-v2.31/review/'
zpath, mode, outdir = sys.argv[1], sys.argv[2], sys.argv[3]
zsha = hashlib.sha256(open(zpath, 'rb').read()).hexdigest()
assert zsha == ZIP_SHA, f'code ZIP SHA-256 {zsha} != pinned {ZIP_SHA}'
z = zipfile.ZipFile(zpath)
dbraw = z.read(PRE + 'research/TIER_LETTER_DATABASE.json')
cfraw = z.read(PRE + 'certificates/generator_cones.json')
db, cf = json.loads(dbraw), json.loads(cfraw)
DBSHA, CFSHA = hashlib.sha256(dbraw).hexdigest(), hashlib.sha256(cfraw).hexdigest()

L1 = ['001001', '001100', '001010', '100001', '100100', '100010', '010001', '010100', '010010']
RP = ['101', '011', '110']
L2 = [lp + r for lp in RP for r in RP]
STATES = ['000000'] + L1 + L2 + ['111111']
IDX = {s: i for i, s in enumerate(STATES)}
assert len(set(STATES)) == 20

# the pilot certificates (C6): chosen for their kind, see GENERATOR_CERTIFICATE_COVERAGE.tsv
PILOT = [('first', 'first-012'), ('first', None), ('mid', 'mid-006'), ('mid', None), ('mid', None), ('last', None),
         ('last', None), ('mid', None)]


def enc(t):
    dW, dn, c = t
    assert 0 <= dW < 256 and 0 <= dn < 256
    return dn + 256 * dW + 256 ** 7 * (2 * abs(c) + (1 if c < 0 else 0))


def letter_src(r):
    ent = []
    for x, y, terms in r['entries']:
        ent.append(f'({IDX[x]}, {IDX[y]}, [{", ".join(str(enc(t)) for t in terms)}])')
    return '[' + ', '.join(ent) + ']'


def pick_pilot():
    """single generator / several generators / parameter-dependent denominator / support 4 / a numerator vanishing on a
    boundary (a = 0 or s = 0), first, mid and last"""
    import itertools
    out = []
    certs = {t: cf['types'][t]['certificates'] for t in ('first', 'mid', 'last')}

    def pfree(c):
        return all(x[0] == 0 and x[1] == 0 for x in c['den'])
    chosen = []
    # first: single generator, parameter-free; first: two generators
    f1 = next(k for k, c in sorted(certs['first'].items()) if len(c['support']) == 1)
    f2 = next(k for k, c in sorted(certs['first'].items()) if len(c['support']) == 2)
    m1 = 'mid-006'
    m2 = next(k for k, c in sorted(certs['mid'].items()) if len(c['support']) == 4)
    m3 = next(k for k, c in sorted(certs['mid'].items()) if not pfree(c) and len(c['support']) >= 2)
    l1 = next(k for k, c in sorted(certs['last'].items()) if len(c['support']) == 4)
    l2 = next(k for k, c in sorted(certs['last'].items()) if not pfree(c) and len(c['support']) == 3)
    # a numerator with a zero constant term (it vanishes at n = 1, W = 1, a corner of the domain)
    m4 = next(k for k, c in sorted(certs['mid'].items())
              if any(all(not (x[0] == 0 and x[1] == 0) for x in num) for num in c['num']) and k not in (m1, m2, m3))
    return [('first', f1), ('first', f2), ('mid', m1), ('mid', m2), ('mid', m3), ('mid', m4), ('last', l1), ('last', l2)]


def gen_sources():
    ids = {t: [r['id'] for r in db['types'][t]] for t in ('first', 'mid', 'last')}
    pos = {t: {k: i for i, k in enumerate(ids[t])} for t in ids}
    parts = []
    for t, nm in (('first', 'firstL'), ('mid', 'midL'), ('last', 'lastL')):
        rows = ',\n'.join('  ' + letter_src(r) for r in db['types'][t])
        parts.append(f'/-- the {len(ids[t])} stored {t}-tier letters (entries: source state, target state, polynomial) -/\n'
                     f'def {nm} : List (List (Nat × Nat × List Nat)) := [\n{rows}\n]\n')
    idsrc = '\n'.join(f'def {t}Ids : List String := [{", ".join(chr(34) + k + chr(34) for k in ids[t])}]' for t in ids)
    data = f'''/-
  Phase 06: the stored 20-state vertex letters of the exterior transfer (TIER_LETTER_DATABASE.json of the frozen v2.31
  code ZIP, SHA-256 {DBSHA}; convention "ours" = Lemma S52), generated by converter/tierdb_to_lean.py.
  States 0..19 as in EL.Transfer.stateBits; a term is the Nat dn + 256 dW + 256^7 (2|c| + [c < 0]), variable 0 = n,
  variable 1 = W (EL.S88.decodeTerm).
-/
namespace EL.TierDB

{idsrc}

{chr(10).join(parts)}
end EL.TierDB
'''
    pil = pick_pilot()
    cs = []
    for t, vid in pil:
        c = cf['types'][t]['certificates'][vid]
        sup = ', '.join(str(pos[t][g]) for g in c['support'])
        den = ', '.join(str(enc(x)) for x in c['den'])
        nums = ', '.join('[' + ', '.join(str(enc(x)) for x in nm) + ']' for nm in c['num'])
        tt = {'first': 0, 'mid': 1, 'last': 2}[t]
        cs.append((f'  ⟨{tt}, {pos[t][vid]}, [{sup}], [{den}], [{nums}]⟩', f'  -- {t} {vid} = sum over {c["support"]}'))
    gens = {t: sorted(pos[t][g] for g in cf['types'][t]['generators']) for t in ('first', 'mid', 'last')}
    certsrc = f'''/-
  Phase 06 (C6): pilot generator-cone certificates from certificates/generator_cones.json of the frozen v2.31 code ZIP
  (SHA-256 {CFSHA}), generated by converter/tierdb_to_lean.py.  A certificate says den * V = sum_i num_i * G_i
  entrywise; tier type 0 = first, 1 = middle, 2 = last; letters by position in EL.TierDB.firstL / midL / lastL.
-/
namespace EL.ConeData

structure CertData where
  typ : Nat
  letter : Nat
  support : List Nat
  den : List Nat
  nums : List (List Nat)

def pilot : List CertData := [
{chr(10).join(a + ("," if i < len(cs) - 1 else "") + b for i, (a, b) in enumerate(cs))}
]

/-- the generator sets (positions) of GENERATOR_CONES: 33 / 282 / 77 -/
def firstGens : List Nat := {gens['first']}
def midGens : List Nat := {gens['mid']}
def lastGens : List Nat := {gens['last']}

end EL.ConeData
'''
    allsrc = []
    for t in ('first', 'mid', 'last'):
        tt = {'first': 0, 'mid': 1, 'last': 2}[t]
        rows = []
        for vid, c in sorted(cf['types'][t]['certificates'].items()):
            sup = ', '.join(str(pos[t][g]) for g in c['support'])
            den = ', '.join(str(enc(x)) for x in c['den'])
            nums = ', '.join('[' + ', '.join(str(enc(x)) for x in nm) + ']' for nm in c['num'])
            rows.append(f'  ⟨{tt}, {pos[t][vid]}, [{sup}], [{den}], [{nums}]⟩')
        allsrc.append(f'/-- all {len(rows)} {t}-tier certificates -/\ndef {t}Certs : List CertData := [\n' + ',\n'.join(rows) + '\n]\n')
    certall = f'''/-
  Phase 06 (C): all 686 generator-cone certificates of certificates/generator_cones.json (frozen v2.31 code ZIP,
  SHA-256 {CFSHA}), generated by converter/tierdb_to_lean.py; same format as EL.ConeData.pilot.
-/
import EnzymeLoadingLean.ConeCertData

namespace EL.ConeData

{chr(10).join(allsrc)}
end EL.ConeData
'''
    return data, certsrc, pil, certall


data, certsrc, pil, certall = gen_sources()
fd, fc = os.path.join(outdir, 'TierDBData.lean'), os.path.join(outdir, 'ConeCertData.lean')
if mode == 'gen':
    open(fd, 'w').write(data)
    open(fc, 'w').write(certsrc)
    open(os.path.join(outdir, 'ConeCertAll.lean'), 'w').write(certall)
    print(f'wrote {fd} ({len(data)} bytes), {fc}; DB SHA-256 {DBSHA}; certificates SHA-256 {CFSHA}; pilot {pil}')
elif mode == 'check':
    ok = open(fd).read() == data and open(fc).read() == certsrc and open(os.path.join(outdir, 'ConeCertAll.lean')).read() == certall
    print(f'TierDBData.lean and ConeCertData.lean vs the frozen ZIP: {"OK" if ok else "MISMATCH"} (DB {DBSHA[:12]}..., certificates {CFSHA[:12]}...)')
    sys.exit(0 if ok else 1)
