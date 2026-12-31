import Mathlib
import ChallengeDefs.LocalLaw.ExteriorAnisotropic
import ChallengeDefs.Stability.Grid

/-! Definitions copied from `AnisotropicLocalLaws.Stability.Exterior` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Set Topology

open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

/-- The lower bound `c_D = 1/C` of `|D|` on `Θ^out`, with `Im h ≤ C η`,
`C = (τ₀⁻¹ + H)²/τ'²`. -/
noncomputable def outCD (τ τ₀ τ' : ℝ) : ℝ := 1 / ((τ₀⁻¹ + imhH τ τ₀) ^ 2 / τ' ^ 2)

/-- The exterior stability constant `max(1, 4 / outCD τ τ₀ τ')`. -/
noncomputable def outC0 (τ τ₀ τ' : ℝ) : ℝ := max 1 (4 / outCD τ τ₀ τ')

end AnisotropicLocalLaws
