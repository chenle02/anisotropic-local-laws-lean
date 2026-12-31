import Mathlib
import ChallengeDefs.Edge.Inversion

/-! Definitions copied from `AnisotropicLocalLaws.Edge.NearEdge` by `scripts/comparator/generate.py`. -/

open Metric Set

open scoped Matrix Matrix.Norms.L2Operator BigOperators Topology ComplexConjugate

namespace AnisotropicLocalLaws

/-- `c₁ = (2/3)√(1/(2K))`. -/
noncomputable def edgeLow (τ₀ τ : ℝ) : ℝ := 2 / 3 * √(1 / (2 * edgeKc τ₀ τ))

/-- `C₁ = 2√(2/τ)`. -/
noncomputable def edgeUp (τ : ℝ) : ℝ := 2 * √(2 / τ)

/-- `c_α = τ₀/(τ₀⁻¹ + 4τ₀⁻² + 1)²`. -/
noncomputable def edgeAlo (τ₀ : ℝ) : ℝ := τ₀ / (τ₀⁻¹ + 4 * τ₀⁻¹ ^ 2 + 1) ^ 2

/-- `C_α = 4τ₀⁻¹/τ²`. -/
noncomputable def edgeAup (τ₀ τ : ℝ) : ℝ := 4 * τ₀⁻¹ / τ ^ 2

end AnisotropicLocalLaws
