import Mathlib.Analysis.CStarAlgebra.Matrix

/-! # Coordinate deletion contracts the operator norm

`coordProj` is the diagonal projection onto a finite subset of coordinates.
`coordProj_opNorm_le_one` proves that it is a contraction.
`norm_deletion_le` and `norm_deletion_le_of_le` transfer operator norm bounds
to every coordinate compression.
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace AnisotropicLocalLaws.Deletion

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The coordinate projection onto a subset of the indices. -/
noncomputable def coordProj (s : Finset n) : Matrix n n ℂ :=
  Matrix.diagonal (fun i => if i ∈ s then (1 : ℂ) else 0)

/-- **A coordinate projection is a contraction**: `‖P‖ ≤ 1`, uniformly in the
subset. -/
theorem coordProj_opNorm_le_one (s : Finset n) : ‖coordProj s‖ ≤ 1 := by
  rw [coordProj, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  by_cases h : i ∈ s <;> simp [h]

/-- For every coordinate subset, `‖PAP‖ ≤ ‖A‖`. -/
theorem norm_deletion_le (s : Finset n) (A : Matrix n n ℂ) :
    ‖coordProj s * A * coordProj s‖ ≤ ‖A‖ := by
  have hP := coordProj_opNorm_le_one s
  have hA := norm_nonneg A
  calc ‖coordProj s * A * coordProj s‖
      ≤ ‖coordProj s * A‖ * ‖coordProj s‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖coordProj s‖ * ‖A‖) * ‖coordProj s‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (1 * ‖A‖) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hP hA) hP (norm_nonneg _)
          (by positivity)
    _ = ‖A‖ := by ring

/-- An operator norm bound is inherited by every coordinate compression. -/
theorem norm_deletion_le_of_le {A : Matrix n n ℂ} {C : ℝ} (hA : ‖A‖ ≤ C)
    (s : Finset n) : ‖coordProj s * A * coordProj s‖ ≤ C :=
  le_trans (norm_deletion_le s A) hA

end AnisotropicLocalLaws.Deletion
