import AnisotropicLocalLaws.LocalLaw.Assumptions

/-! The assumptions exclude the matrix `A = 0`. -/

open AnisotropicLocalLaws
open scoped Matrix.Norms.L2Operator

theorem zero_matrix_excluded {n : ℕ} (hn : 1 ≤ n) (M : RowModel.{0} n) (hA : M.A = 0)
    {τ₀ C4 cχ : ℝ} {r : ℝ → ℝ → ℕ} (h0 : 0 < τ₀) : ¬ ModelAt M τ₀ C4 cχ r := by
  intro H
  have h := H.norm_A_low hn
  rw [hA] at h
  have h' : cx (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by ext i j; simp [cx]
  rw [h', norm_zero] at h
  exact absurd h (not_le.mpr h0)
