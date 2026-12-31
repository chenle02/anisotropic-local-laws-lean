import Mathlib
import ChallengeDefs.Component.RegularBulk
import ChallengeDefs.Dyson.ImaginaryPartCriterion

/-! Definitions copied from `AnisotropicLocalLaws.Component.BulkLowerBound` by `scripts/comparator/generate.py`. -/

open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

/-- The bulk lower bound `imhLow ω τ τ₀ * ω * τ₀ / (2 * (1 + 1/(τ₀²ω))²)`. -/
noncomputable def cDbulk (ω τ τ₀ : ℝ) : ℝ :=
  imhLow ω τ τ₀ * ω * τ₀ / (2 * (1 + 1 / (τ₀ * ω) * τ₀⁻¹) ^ 2)

end AnisotropicLocalLaws
