import Mathlib
import ChallengeDefs.Truncation.Matrix

/-! Definitions copied from `AnisotropicLocalLaws.Comparison.MatchedLaw` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Finset ProbabilityTheory

open scoped BigOperators

namespace AnisotropicLocalLaws

/-- `ν` is a probability law on `[-c, c]` with the first four moments of `ρ`. -/
structure IsPartner (ρ ν : Measure ℝ) (c : ℝ) : Prop where
  prob : IsProbabilityMeasure ν
  bdd : ∀ᵐ x ∂ν, |x| ≤ c
  mom : ∀ k : ℕ, 1 ≤ k → k ≤ 4 → ∫ x, x ^ k ∂ν = ∫ x, x ^ k ∂ρ

end AnisotropicLocalLaws
