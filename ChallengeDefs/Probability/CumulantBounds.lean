import Mathlib
import ChallengeDefs.Fluctuation.TruncatedEntries

/-! Definitions copied from `AnisotropicLocalLaws.Probability.CumulantBounds` by `scripts/comparator/generate.py`. -/

open MeasureTheory ProbabilityTheory Finset Filter

open scoped BigOperators Topology ENNReal

namespace AnisotropicLocalLaws

section Kappa

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The characteristic function `t ↦ E e^{itξ}`. -/
noncomputable def chf (ξ : Ω → ℝ) (μ : Measure Ω) (t : ℝ) : ℂ :=
  ∫ ω, Complex.exp (t * ξ ω * Complex.I) ∂μ

/-- The cumulant `(-i)^k` times the `k`th derivative of `log E exp(itξ)` at zero. -/
noncomputable def kappa (k : ℕ) (ξ : Ω → ℝ) (μ : Measure Ω) : ℂ :=
  (-Complex.I) ^ k * iteratedDeriv k (fun t : ℝ => Complex.log (chf ξ μ t)) 0

end Kappa

end AnisotropicLocalLaws
