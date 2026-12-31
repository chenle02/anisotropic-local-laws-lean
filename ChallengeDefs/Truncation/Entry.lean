import Mathlib
import ChallengeDefs.Fluctuation.TruncatedEntries

/-! Definitions copied from `AnisotropicLocalLaws.Truncation.Entry` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Finset ProbabilityTheory

open scoped BigOperators

namespace AnisotropicLocalLaws

section Scalar

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A measurable centered entry with variance 1/n, integrable fourth power, and
fourth moment at most `C4/n²`. -/
structure NormalizedEntry (P : Measure Ω) (ξ : Ω → ℝ) (n : ℕ) (C4 : ℝ) : Prop where
  meas : Measurable ξ
  int4 : Integrable (fun ω => ξ ω ^ 4) P
  mean : ∫ ω, ξ ω ∂P = 0
  var : ∫ ω, ξ ω ^ 2 ∂P = (n : ℝ)⁻¹
  fourth : ∫ ω, ξ ω ^ 4 ∂P ≤ C4 / (n : ℝ) ^ 2

/-- `x 1(|x| ≤ t)`. -/
noncomputable def cutE (t x : ℝ) : ℝ := if |x| ≤ t then x else 0

/-- `E ž`, `ž = ξ 1(|ξ| ≤ t)`. -/
noncomputable def meanE (P : Measure Ω) (ξ : Ω → ℝ) (t : ℝ) : ℝ := ∫ ω, cutE t (ξ ω) ∂P

/-- `s = √(n Var ž)`. -/
noncomputable def sdE (P : Measure Ω) (ξ : Ω → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  √((n : ℝ) * variance (fun ω => cutE t (ξ ω)) P)

/-- The centered, variance-normalized truncation `(ž - E ž)/s`. -/
noncomputable def truncE (P : Measure Ω) (ξ : Ω → ℝ) (n : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  (cutE t (ξ ω) - meanE P ξ t) / sdE P ξ n t

variable [IsProbabilityMeasure P] {ξ : Ω → ℝ} {n : ℕ} {C4 t : ℝ}

end Scalar

end AnisotropicLocalLaws
