import Mathlib
import ChallengeDefs.Component.LineAboveGap
import ChallengeDefs.Dyson.SupportData
import ChallengeDefs.Edge.EdgeBounds

/-! Definitions copied from `AnisotropicLocalLaws.Dyson.EquivalentDerivative` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Set

open scoped Matrix Matrix.Norms.L2Operator BigOperators Topology

namespace AnisotropicLocalLaws

/-- The constant for the derivative bound on Π, in terms of τ₀ and a resolvent bound b. -/
noncomputable def piDerC (τ₀ b : ℝ) : ℝ :=
  (b + τ₀⁻¹ * b + τ₀⁻¹ * b ^ 2) ^ 2 * (1 + τ₀⁻¹ ^ 2 * b ^ 2)

end AnisotropicLocalLaws
