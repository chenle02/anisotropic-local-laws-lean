import Mathlib
import ChallengeDefs.Dyson.RealBranch
import ChallengeDefs.Edge.EdgeBounds

/-! Definitions copied from `AnisotropicLocalLaws.Edge.LowerBoundD` by `scripts/comparator/generate.py`. -/

open Metric Set

open scoped Matrix Matrix.Norms.L2Operator BigOperators Topology

namespace AnisotropicLocalLaws

section Matrix

variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ} {τ₀ τ e he : ℝ}

/-- The lower bound of `|D|` away from the edge point:
`c_D = min{(3/4)τ c₁ √(τ_*/32), τ_*/H}`. -/
noncomputable def edgeCD (τ₀ τ : ℝ) : ℝ :=
  min (3 / 4 * τ * (edgeLow τ₀ τ * √(edgeTau τ₀ τ / 32))) (edgeTau τ₀ τ / imhH τ τ₀)

end Matrix

end AnisotropicLocalLaws
