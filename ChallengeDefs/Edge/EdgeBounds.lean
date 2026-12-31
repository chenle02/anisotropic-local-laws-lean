import Mathlib
import ChallengeDefs.Edge.SupportNearEdge

/-! Definitions copied from `AnisotropicLocalLaws.Edge.EdgeBounds` by `scripts/comparator/generate.py`. -/

open Metric Set MeasureTheory

open scoped Matrix Matrix.Norms.L2Operator BigOperators Topology ComplexConjugate

namespace AnisotropicLocalLaws

/-- The bound of `‖M‖ + ‖R‖`. -/
noncomputable def edgeCM (τ₀ τ : ℝ) : ℝ :=
  max (2 / τ + 2 * edgeL τ₀ τ) (imhUp (edgeTau τ₀ τ) τ τ₀)

/-- The lower comparison constant for the scalar edge bounds. -/
noncomputable def edgeClo (τ₀ τ : ℝ) : ℝ :=
  min (edgeLow τ₀ τ * min 1 (edgeAlo τ₀))
    (min (edgeTau τ₀ τ) (imhLow (edgeTau τ₀ τ) τ τ₀) / √(2 / τ))

/-- The upper comparison constant for the scalar edge bounds. -/
noncomputable def edgeCup (τ₀ τ : ℝ) : ℝ :=
  max (edgeUp τ * max 1 (edgeAup τ₀ τ))
    (max (imhH τ τ₀ + 4 * τ₀⁻¹ ^ 2) (τ₀⁻¹ / edgeTau τ₀ τ) * (√(2 / τ) / edgeTau τ₀ τ))

/-- The domain with bounded energy and height and real part close to the edge. -/
def ThetaEdge (τ τ' e : ℝ) : Set ℂ :=
  {z | |z.re| ≤ τ⁻¹ ∧ |z.re - e| ≤ τ' ∧ 0 < z.im ∧ z.im ≤ τ⁻¹}

end AnisotropicLocalLaws
