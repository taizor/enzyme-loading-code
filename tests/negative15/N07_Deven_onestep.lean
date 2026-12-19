-- Fail-closed (Phase 15): comparison (D) for even T cannot be written in c, d of the shifted path at tier L - 2
-- alone (variables C ≥ 1, D ≥ 0): at u = N = n = 1, C = 1, D = 4 the sub-path form is
-- (β, δ) = fLast((N+1)C+1, (N+1)D-1, n) = (19, 2) and the path form fMain(u(C+D)+D, C, N, n) = (31, 28), so
-- 2Δβ - Δδ = 24 - 26 = -2 < 0.  H1Poly.P_Deven therefore steps back one more tier (c, d at tier L - 3).
example : (0 : Int) ≤ 2 * (31 - 19) - (28 - 2) := by decide
