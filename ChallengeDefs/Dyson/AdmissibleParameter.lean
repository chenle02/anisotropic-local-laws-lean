import Mathlib
import ChallengeDefs.Resolvent.ModelBounds

/-! Definitions copied from `AnisotropicLocalLaws.Dyson.AdmissibleParameter` by `scripts/comparator/generate.py`. -/

open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

/-- The normalized trace `n⁻¹ Tr (B - hI)⁻¹` for real `h`. -/
noncomputable def mtilde (n : Type*) [Fintype n] {p : Type*} [Fintype p] [DecidableEq p]
    (B : Matrix p p ℝ) (h : ℝ) : ℝ :=
  (Fintype.card n : ℝ)⁻¹ * Matrix.trace ((B - h • (1 : Matrix p p ℝ))⁻¹)

/-- The admissible domain `𝒟 = {h ∈ ℝ \ spec(B) : det(I + m̃(h) A) ≠ 0}`. -/
def admD {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
    (B : Matrix p p ℝ) (A : Matrix n n ℝ) : Set ℝ :=
  {h | h ∉ spectrum ℝ B ∧ (1 + mtilde n B h • A).det ≠ 0}

end AnisotropicLocalLaws
