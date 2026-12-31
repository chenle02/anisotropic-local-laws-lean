import Mathlib
import ChallengeDefs.Edge.RegularEdge

/-! Definitions copied from `AnisotropicLocalLaws.Edge.Derivatives` by `scripts/comparator/generate.py`. -/

open Metric Set

open scoped Matrix Matrix.Norms.L2Operator BigOperators Topology ComplexConjugate

namespace AnisotropicLocalLaws

/-- The constant `2 * (τ₀⁻¹ + 4*τ₀⁻² + 1)^2 / τ^2` for the auxiliary inverse bound. -/
noncomputable def edgeL (τ₀ τ : ℝ) : ℝ := 2 * (τ₀⁻¹ + 4 * τ₀⁻¹ ^ 2 + 1) ^ 2 / τ ^ 2

/-- `r₁ = min(τ/2, τ₀²τ²/(8L))`. -/
noncomputable def edgeR1 (τ₀ τ : ℝ) : ℝ := min (τ / 2) (τ₀ ^ 2 * τ ^ 2 / (8 * edgeL τ₀ τ))

/-- `K₀ = 4τ₀⁻² + 1 + 2Lτ₀⁻¹`. -/
noncomputable def edgeK0 (τ₀ τ : ℝ) : ℝ := 4 * τ₀⁻¹ ^ 2 + 1 + 2 * edgeL τ₀ τ * τ₀⁻¹

end AnisotropicLocalLaws
