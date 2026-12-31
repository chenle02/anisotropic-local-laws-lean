import Mathlib
import ChallengeDefs.LinearAlgebra.SchurComplement

/-! Definitions copied from `AnisotropicLocalLaws.LinearAlgebra.ProjectedWard` by `scripts/comparator/generate.py`. -/

open scoped Matrix

namespace AnisotropicLocalLaws

/-- The matrix imaginary part is `(G - Gᴴ) / (2i)`. -/
noncomputable def matrixImaginaryPart {p : Type*} (G : Matrix p p ℂ) : Matrix p p ℂ :=
  (2 * Complex.I)⁻¹ • (G - Gᴴ)

/-- Entrywise real input implies equality of adjoint and transpose. -/
theorem real_matrix_adjoint_transpose
    {p n : Type*} (X : Matrix n p ℝ) :
    (X.map Complex.ofReal)ᴴ = (X.map Complex.ofReal)ᵀ := by
  ext i j
  simp [Matrix.conjTranspose_apply]

/-- The complexification of a real symmetric matrix is Hermitian. -/
theorem real_symmetric_matrix_hermitian
    {p : Type*} (B : Matrix p p ℝ) (hB : Bᵀ = B) :
    (B.map Complex.ofReal)ᴴ = B.map Complex.ofReal := by
  rw [real_matrix_adjoint_transpose, ← Matrix.transpose_map, hB]

end AnisotropicLocalLaws
