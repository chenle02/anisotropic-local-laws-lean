import Mathlib
import ChallengeDefs.BoundedSupport.EdgeGrid
import ChallengeDefs.Dyson.LimitingMeasure
import ChallengeDefs.Edge.GridMoves
import ChallengeDefs.Edge.LowerBoundD

/-! Definitions copied from `AnisotropicLocalLaws.BoundedSupport.EdgeLaw` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Metric Set

open scoped Matrix Matrix.Norms.L2Operator BigOperators Topology

namespace AnisotropicLocalLaws

/-- `ε_n = (3/2)(n⁻⁵ + C_φ K n⁻³)`, the size of the moves of `P` and `Q`. -/
noncomputable def edgeLawEps (τ₀ τ K : ℝ) (n : ℕ) : ℝ :=
  3 / 2 * (mesh n + edgeCphi τ₀ τ * (K * (n : ℝ) ^ (-3 : ℝ)))

end AnisotropicLocalLaws
