import Mathlib.Analysis.SpecificLimits.Normed
import AnisotropicLocalLaws.LinearAlgebra.BilinearNorm
import AnisotropicLocalLaws.LinearAlgebra.Frobenius
import AnisotropicLocalLaws.LinearAlgebra.ProjectedDiagonal

/-! # Trace pairings and squared Frobenius norms

`trace_conjTranspose_mul_eq` writes the Hilbert-Schmidt pairing as a sum over entries.
`frobSq_eq_flat` writes the squared Frobenius norm as a sum over a product index.
-/


open scoped Matrix Matrix.Norms.L2Operator BigOperators ComplexInnerProductSpace
open AnisotropicLocalLaws.Frobenius

namespace AnisotropicLocalLaws.TraceFrobenius

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- The trace of `Aᴴ B` is the Hilbert-Schmidt pairing, written as a single sum
over the flattened index. -/
theorem trace_conjTranspose_mul_eq {m : Type*} [Fintype m] (A B : Matrix m n ℂ) :
    Matrix.trace (Aᴴ * B) = ∑ p : n × m, (starRingEnd ℂ) (A p.2 p.1) * B p.2 p.1 := by
  rw [Matrix.trace, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply]

omit [DecidableEq n] in
/-- The flattened sum of squared entry norms equals the squared Frobenius norm. -/
theorem frobSq_eq_flat {m : Type*} [Fintype m] (A : Matrix m n ℂ) :
    frobSq A = ∑ p : n × m, ‖A p.2 p.1‖ ^ 2 := by
  show (∑ i, ∑ j, ‖A i j‖ ^ 2) = _
  rw [Fintype.sum_prod_type]
  exact Finset.sum_comm

end AnisotropicLocalLaws.TraceFrobenius
