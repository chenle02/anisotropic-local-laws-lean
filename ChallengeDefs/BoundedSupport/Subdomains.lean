import Mathlib
import ChallengeDefs.BoundedSupport.Iteration

/-! Definitions copied from `AnisotropicLocalLaws.BoundedSupport.Subdomains` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Finset

open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section Av

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {U : ℕ → Type*}

/-- The averaged scale `χ^2/(√(κE + η) + χ) + 1/(n*η)`. -/
noncomputable def PsiAv (z : ∀ n, U n → ℂ) (κE : ∀ n, U n → ℝ) (χ : ℕ → ℝ) (n : ℕ) (u : U n) : ℝ :=
  χ n ^ 2 / (√(κE n u + (z n u).im) + χ n) + ((n : ℝ) * (z n u).im)⁻¹

end Av

end AnisotropicLocalLaws
