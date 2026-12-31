import Mathlib
import ChallengeDefs.BoundedSupport.EdgeLawEntries
import ChallengeDefs.Component.BulkLowerBound
import ChallengeDefs.LocalLaw.ExteriorAnisotropic

/-! Definitions copied from `AnisotropicLocalLaws.LocalLaw.EdgeDomain` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Metric Set

open scoped Matrix Matrix.Norms.L2Operator BigOperators Topology

universe u v

namespace AnisotropicLocalLaws

/-- The edge domain with lower cutoff n⁻¹⁺ᵋ and top height ε⁻¹. -/
def edgeStrip (ε τ τA τ' : ℝ) (Atoms : ℕ → Set ℝ) (e : ℕ → ℝ) : ℕ → Set ℂ :=
  ThetaStrip ε τA Atoms fun n => {E | |E| ≤ τ⁻¹ ∧ |E - e n| ≤ τ'}

end AnisotropicLocalLaws
