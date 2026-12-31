import Mathlib
import ChallengeDefs.BoundedSupport.EdgeSet
import ChallengeDefs.Comparison.MatchedLaw
import ChallengeDefs.LocalLaw.BulkDomain

/-! Definitions copied from `AnisotropicLocalLaws.BoundedSupport.BulkAndExterior` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Metric Set

open scoped Matrix Matrix.Norms.L2Operator BigOperators Topology

universe u v

namespace AnisotropicLocalLaws

/-- The constant `c` of `Ψ ≥ c/√(nη)` in a regular bulk component with `c_{τ,τ'/2} ≥ c₀`. -/
noncomputable def bulkPsiLo (τ₀ τ τ' c₀ : ℝ) : ℝ := √(imhLow (bulkOm c₀ τ') τ τ₀)

/-- The constant `C` of `Ψ ≤ C/√(nη)` in a regular bulk component with `c_{τ,τ'/2} ≥ c₀`. -/
noncomputable def bulkPsiUp (τ₀ τ' c₀ : ℝ) : ℝ := √(1 / (τ₀ * bulkOm c₀ τ')) + 1

/-- The constant `c` of `Ψ ≥ c (1/√n + 1/(nη))` on `Θ^out`. -/
noncomputable def extPsiLo (τ₀ τ : ℝ) : ℝ := min 1 √(τ₀ / (τ₀⁻¹ + imhH τ τ₀) ^ 2)

/-- The constant `C` of `Ψ ≤ C (1/√n + 1/(nη))` on `Θ^out`. -/
noncomputable def extPsiUp (τ₀ τ' : ℝ) : ℝ := max 1 √(τ₀⁻¹ / τ' ^ 2)

end AnisotropicLocalLaws
