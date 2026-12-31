import AnisotropicLocalLaws.Probability.CutoffMoments

/-! # Support bounds and second moments

`abs_moment_le_of_variance_le` bounds higher absolute moments by `n⁻¹ q^(r - 2)`
using the support bound `|X| ≤ q` and a second-moment bound `E X² ≤ 1/n`.
`abs_moment_le` gives the same estimate for equality of the second moment.
`one_le_mul_sq` deduces `1 ≤ n q²` when `n > 0`.
-/

open MeasureTheory

namespace AnisotropicLocalLaws.SupportMoments

/-- If `|X| ≤ q` almost surely and `E X² ≤ 1/n`, then
`E |X|^r ≤ n⁻¹ q^(r - 2)` for every integer `r ≥ 2`. -/
theorem abs_moment_le_of_variance_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ)
    (hX : AEStronglyMeasurable X μ) (q n : ℝ)
    (hb : ∀ᵐ ω ∂μ, |X ω| ≤ q) (r : ℕ) (hr : 2 ≤ r)
    (hv : (∫ ω, X ω ^ 2 ∂μ) ≤ 1 / n) :
    (∫ ω, |X ω| ^ r ∂μ) ≤ (1 / n) * q ^ (r - 2) := by
  have hq : (0 : ℝ) ≤ q := AnisotropicLocalLaws.cutoff_nonneg μ X q hb
  have hc := AnisotropicLocalLaws.support_moment_reduction μ X hX q hb r 2 hr
  simp only [sq_abs] at hc
  calc (∫ ω, |X ω| ^ r ∂μ)
      ≤ q ^ (r - 2) * (∫ ω, X ω ^ 2 ∂μ) := hc
    _ ≤ q ^ (r - 2) * (1 / n) := mul_le_mul_of_nonneg_left hv (pow_nonneg hq _)
    _ = (1 / n) * q ^ (r - 2) := mul_comm _ _

/-- If `|X| ≤ q` almost surely and `E X² = 1/n`, then
`E |X|^r ≤ n⁻¹ q^(r - 2)` for every integer `r ≥ 2`. -/
theorem abs_moment_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ)
    (hX : AEStronglyMeasurable X μ) (q n : ℝ)
    (hb : ∀ᵐ ω ∂μ, |X ω| ≤ q) (r : ℕ) (hr : 2 ≤ r)
    (hv : (∫ ω, X ω ^ 2 ∂μ) = 1 / n) :
    (∫ ω, |X ω| ^ r ∂μ) ≤ (1 / n) * q ^ (r - 2) :=
  abs_moment_le_of_variance_le μ X hX q n hb r hr hv.le

/-- For `n > 0`, an almost sure bound `|X| ≤ q` and second moment `1/n` imply `1 ≤ n q²`. -/
theorem one_le_mul_sq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ)
    (hX : AEStronglyMeasurable X μ) (q n : ℝ) (hn : 0 < n)
    (hb : ∀ᵐ ω ∂μ, |X ω| ≤ q) (hv : (∫ ω, X ω ^ 2 ∂μ) = 1 / n) :
    1 ≤ n * q ^ 2 := by
  have h := AnisotropicLocalLaws.cutoff_variance_bound μ X hX q n hb hv
  have hmul : n * (1 / n) ≤ n * q ^ 2 := mul_le_mul_of_nonneg_left h hn.le
  rwa [mul_one_div, div_self hn.ne'] at hmul

end AnisotropicLocalLaws.SupportMoments
