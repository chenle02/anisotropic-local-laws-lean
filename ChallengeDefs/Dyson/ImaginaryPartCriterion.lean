import Mathlib
import ChallengeDefs.BoundedSupport.Iteration

/-! Definitions copied from `AnisotropicLocalLaws.Dyson.ImaginaryPartCriterion` by `scripts/comparator/generate.py`. -/

open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

/-- The bound `H = 8 τ₀⁻² (1 + 2τ⁻¹)` for `|h(z)|` on `|z| ≤ 2τ⁻¹`. -/
noncomputable def imhH (τ τ0 : ℝ) : ℝ := 8 * τ0⁻¹ ^ 2 * (1 + 2 * τ⁻¹)

/-- The lower bound `c = ω τ₀ / (τ₀⁻¹ + H)²` for the imaginary part of m. -/
noncomputable def imhLow (ω τ τ0 : ℝ) : ℝ := ω * τ0 / (τ0⁻¹ + imhH τ τ0) ^ 2

/-- The resolvent bound `C = ω⁻¹ + 2 / (ω τ₀ c)`. -/
noncomputable def imhUp (ω τ τ0 : ℝ) : ℝ := ω⁻¹ + 2 / (ω * τ0 * imhLow ω τ τ0)

end AnisotropicLocalLaws
