import Mathlib

/-! Definitions copied from `AnisotropicLocalLaws.Stieltjes.StieltjesTransform` by `scripts/comparator/generate.py`. -/

namespace AnisotropicLocalLaws.StieltjesTransform

open MeasureTheory Complex

variable {μ : Measure ℝ} {z : ℂ}

/-- The Stieltjes transform of a measure on `ℝ`, `m z = ∫ (x - z)⁻¹ dμ`.  This
is mathlib's `MeasureTheory.resolventTransform` for the pair `(ℝ, ℂ)`, written
out; see `stieltjes_eq_resolventTransform`. -/
noncomputable def stieltjes (μ : Measure ℝ) (z : ℂ) : ℂ :=
  ∫ x : ℝ, ((x : ℂ) - z)⁻¹ ∂μ

open MeasureTheory Complex

variable {μ : Measure ℝ} {z : ℂ}

open MeasureTheory

variable {μ : Measure ℝ}

open MeasureTheory

end AnisotropicLocalLaws.StieltjesTransform
