import Mathlib
import ChallengeDefs.Fluctuation.Averaged
import ChallengeDefs.Fluctuation.UpsilonDerivative

/-! Definitions copied from `AnisotropicLocalLaws.BoundedSupport.Iteration` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Finset

open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section Seq

variable {U : ℕ → Type*}

/-- The control parameter `√(Im m/(n*η)) + 1/(n*η)`. -/
noncomputable def PsiT (z : ∀ n, U n → ℂ) (im_m : ∀ n, U n → ℝ) (n : ℕ) (u : U n) : ℝ :=
  √((n : ℝ)⁻¹ * (im_m n u / (z n u).im)) + ((n : ℝ) * (z n u).im)⁻¹

variable (z : ∀ n, U n → ℂ) (im_m : ∀ n, U n → ℝ) (χ : ℕ → ℝ) (c₁ : ℝ)

end Seq

end AnisotropicLocalLaws
