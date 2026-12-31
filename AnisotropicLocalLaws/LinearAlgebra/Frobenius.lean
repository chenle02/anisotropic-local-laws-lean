import AnisotropicLocalLaws.LinearAlgebra.PencilNorm

/-! # Squared Frobenius norm

`frobSq` is the sum of the squared norms of all matrix entries.
`frobSq_nonneg` proves that this quantity is nonnegative.
-/


open scoped Matrix Matrix.Norms.L2Operator BigOperators ComplexInnerProductSpace

namespace AnisotropicLocalLaws.Frobenius

/-- The squared Frobenius norm, summed over rows and columns. -/
noncomputable def frobSq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) : ℝ :=
  ∑ i, ∑ j, ‖A i j‖ ^ 2

theorem frobSq_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    0 ≤ frobSq A := by
  unfold frobSq
  positivity

end AnisotropicLocalLaws.Frobenius
