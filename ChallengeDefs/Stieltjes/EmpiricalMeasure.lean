import Mathlib
import ChallengeDefs.Stieltjes.StieltjesTransform

/-! Definitions copied from `AnisotropicLocalLaws.Stieltjes.EmpiricalMeasure` by `scripts/comparator/generate.py`. -/

open MeasureTheory Matrix

open scoped BigOperators ENNReal

noncomputable section

namespace AnisotropicLocalLaws.EmpiricalMeasure

/-- The empirical measure of a finite family of reals, `card⁻¹ ∑ δ_{v i}`. -/
noncomputable def empiricalMeasure {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    Measure ℝ :=
  (Fintype.card ι : ℝ≥0∞)⁻¹ • ∑ i : ι, Measure.dirac (v i)

end AnisotropicLocalLaws.EmpiricalMeasure

end
