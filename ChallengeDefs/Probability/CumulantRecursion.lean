import Mathlib

/-! Definitions copied from `AnisotropicLocalLaws.Probability.CumulantRecursion` by `scripts/comparator/generate.py`. -/

open MeasureTheory ProbabilityTheory Real Filter

open scoped ENNReal NNReal Topology

namespace AnisotropicLocalLaws.CumulantRecursion

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ}

/-- The `n`th derivative of the cumulant generating function at zero. -/
noncomputable def cumulant (n : ℕ) (X : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  iteratedDeriv n (cgf X μ) 0

end AnisotropicLocalLaws.CumulantRecursion
