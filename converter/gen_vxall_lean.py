#!/usr/bin/env python3
"""Phase 12: write EnzymeLoadingLean/VxAll.lean (C1U for the 34 chain-certified classes: 32 vertex + 2 base4)."""
import sys, os, json
repo = sys.argv[1]
d = json.load(open(os.path.join(repo, 'certs', 'vx_certs.json')))
us = sorted(int(u) for u in d)
ch = [us[i:i + 2] for i in range(0, len(us), 2)]
ch0 = [us[i:i + 7] for i in range(0, len(us), 7)]
mod = {u: k for k, c in enumerate(ch) for u in c}
mod0 = {u: k for k, c in enumerate(ch0) for u in c}
L = ['/-', '  Phase 12: C1U for the 34 classes certified by the chain decomposition (the 32 vertex classes and the 2 base4',
     '  classes), on every actual path with W ≥ W* and every m (m = 0: `VxM0`, m ≥ 1: `VxClass`); and the remaining',
     '  obligation of Phase 11 reduced to the first family (`remaining_hU14`).', '-/']
L += ['import EnzymeLoadingLean.VxCheck%d' % k for k in range(len(ch))]
L += ['import EnzymeLoadingLean.VxD0m%d' % k for k in range(len(ch0))]
L += ['import EnzymeLoadingLean.ULowGAll', '', 'namespace EL.Vx',
      'open EL EL.S88 EL.Path EL.S88Asm EL.TailCov EL.ULowM EL.ULowDom EL.RemSet EL.ULowG', '',
      'def vxList : List Nat := [%s]' % ','.join(map(str, us)), '']
for u in us:
    L.append('theorem c1u_%d (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) : C1U n W m %d := by' % (u, u))
    L.append('  rcases m with _ | m')
    L.append('  · exact C1U_of_vx0 n hn W hW %d (by norm_num) _ _ D0m%d.ok_%d' % (u, mod0[u], u))
    L.append('  · exact C1U_of_vx n hn (m + 1) (by omega) W hW %d (by norm_num) _ _ Data%d.ok_%d' % (u, mod[u], u))
    L.append('')
L.append('/-- **C1U for the 34 chain-certified classes** (every m, real paths) -/')
L.append('theorem C1U_vx34 (n : ℕ → ℝ) (hn : ∀ s, 1 ≤ n s) (m : ℕ) (W : ℝ) (hW : WstarT n (m + 4) ≤ W) :')
L.append('    ∀ u ∈ vxList, C1U n W m u := by')
L.append('  intro u hu')
L.append('  simp only [vxList, List.mem_cons, List.not_mem_nil, or_false] at hu')
L.append('  rcases hu with %s' % ' | '.join(['rfl'] * len(us)))
for u in us:
    L.append('  · exact c1u_%d n hn m W hW' % u)
L += ['', 'theorem vertex_sub : ∀ u ∈ vertexIds, u ∈ vxList := by decide +kernel',
      'theorem base4_sub : ∀ u ∈ Data.base4Ids, u ∈ vxList := by decide', '',
      '/-- **the remaining obligation reduced to the first family**: every U class outside the first family (mode 4)',
      'satisfies C1U on every integer path with W ≥ W*, for every m -/',
      'theorem remaining_hU14 (N : ℕ → ℕ) (hN : ∀ t, 1 ≤ N t) (m : ℕ) (W : ℝ)',
      '    (hW : WstarT (fun t => (N t : ℝ)) (m + 4) ≤ W) :',
      '    ∀ u < 1716, gd EL.TailPart.uModeC u 9 ≠ 4 → C1U (fun t => (N t : ℝ)) W m u := by',
      '  have hn : ∀ t, 1 ≤ (fun t => (N t : ℝ)) t := fun t => by show (1 : ℝ) ≤ (N t : ℝ); exact_mod_cast hN t',
      '  exact remaining_hU13 N hN m W hW (fun u hu => C1U_vx34 _ hn m W hW u (vertex_sub u hu))',
      '    (fun _ u hu => C1U_vx34 _ hn m W hW u (base4_sub u hu))', '', 'end EL.Vx']
open(os.path.join(repo, 'EnzymeLoadingLean', 'VxAll.lean'), 'w').write('\n'.join(L) + '\n')
print(len(us), len(ch), len(ch0))
