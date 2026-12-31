import Mathlib
import ChallengeDefs.Examples.HeavyMatrix
import ChallengeDefs.LocalLaw.ExteriorAnisotropic

/-! Definitions copied from `AnisotropicLocalLaws.Examples.HeavyInstance` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Finset ProbabilityTheory

open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

/-- The product law of an `n × p(n)` array of independent copies of `y ∼ ρ`. -/
noncomputable def arrMu (ρ : Measure ℝ) (p : ℕ → ℕ) (n : ℕ) : Measure (ArrΩ p n) :=
  Measure.pi fun _ => ρ

end AnisotropicLocalLaws
