import Mathlib
import ChallengeDefs.Edge.QuadraticEstimate

/-! Definitions copied from `AnisotropicLocalLaws.Edge.GridMoves` by `scripts/comparator/generate.py`. -/

open Metric Set

open scoped Matrix Matrix.Norms.L2Operator BigOperators Topology

namespace AnisotropicLocalLaws

/-- `C_φ = τ₀⁻²(4/ϑ)²`, the Lipschitz constant of `φ` near `m(w)`. -/
noncomputable def edgeCphi (τ₀ τ : ℝ) : ℝ := τ₀⁻¹ ^ 2 * (4 / edgeTh τ₀ τ) ^ 2

end AnisotropicLocalLaws
