import Mathlib
import ChallengeDefs.Probability.HigherCumulants

/-! Definitions copied from `AnisotropicLocalLaws.Fluctuation.MomentRecursion` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Finset

open scoped BigOperators

namespace AnisotropicLocalLaws

section One

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- `Y^{e-1} conj(Y)^e`. -/
noncomputable def Wpow (e : ℕ) (w : ℂ) : ℂ := w ^ (e - 1) * (starRingEnd ℂ w) ^ e

variable {St : Type*} [Fintype St]

end One

end AnisotropicLocalLaws
