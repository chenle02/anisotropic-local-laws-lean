import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import AnisotropicLocalLaws.Probability.MomentNormalization

/-! # Moments under an almost sure support bound

`cutoff_nonneg` proves that a support bound on a probability space is nonnegative.
`bounded_abs_power_integrable` proves integrability of every absolute integer power.
`support_moment_reduction` compares higher and lower moments using the support bound,
and `cutoff_variance_bound` bounds the second moment by its square.
-/

open MeasureTheory Filter
open scoped ENNReal

namespace AnisotropicLocalLaws

theorem cutoff_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (h : Ω → ℝ) (q : ℝ)
    (hb : ∀ᵐ ω ∂μ, |h ω| ≤ q) : 0 ≤ q := by
  obtain ⟨ω, hω⟩ := hb.exists
  exact (abs_nonneg _).trans hω

theorem bounded_abs_power_integrable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (h : Ω → ℝ)
    (hh : AEStronglyMeasurable h μ) (q : ℝ)
    (hb : ∀ᵐ ω ∂μ, |h ω| ≤ q) (r : ℕ) :
    Integrable (fun ω => |h ω|^r) μ := by
  apply (integrable_const (q^r)).mono' (hh.norm.pow r)
  filter_upwards [hb] with ω hω
  simpa only [Pi.pow_apply, Real.norm_eq_abs, abs_pow, abs_abs] using
    (pow_le_pow_left₀ (abs_nonneg (h ω)) hω r)

theorem support_moment_reduction {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (h : Ω → ℝ)
    (hh : AEStronglyMeasurable h μ) (q : ℝ)
    (hb : ∀ᵐ ω ∂μ, |h ω| ≤ q) (r t : ℕ) (htr : t ≤ r) :
    (∫ ω, |h ω|^r ∂μ) ≤ q^(r-t)*(∫ ω, |h ω|^t ∂μ) := by
  rw [← integral_const_mul]
  apply integral_mono_ae (bounded_abs_power_integrable μ h hh q hb r)
    ((bounded_abs_power_integrable μ h hh q hb t).const_mul _)
  filter_upwards [hb] with ω hω
  calc
    |h ω|^r = |h ω|^(r-t)*|h ω|^t := by rw [← pow_add, Nat.sub_add_cancel htr]
    _ ≤ q^(r-t)*|h ω|^t := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) hω _) (pow_nonneg (abs_nonneg _) _)

theorem cutoff_variance_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (h : Ω → ℝ)
    (hh : AEStronglyMeasurable h μ) (q n : ℝ)
    (hb : ∀ᵐ ω ∂μ, |h ω| ≤ q) (hv : (∫ ω, h ω^2 ∂μ) = 1/n) :
    1/n ≤ q^2 := by
  have hc := support_moment_reduction μ h hh q hb 2 0 (by omega)
  simpa only [Nat.sub_zero, pow_zero, integral_const, probReal_univ,
    one_smul, mul_one, sq_abs, hv] using hc

end AnisotropicLocalLaws
