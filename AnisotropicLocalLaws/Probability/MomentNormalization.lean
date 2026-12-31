import Mathlib.Tactic.IntervalCases
import AnisotropicLocalLaws.Probability.MomentPartner

/-! # Rescaling moments and matching four moments

`integral_scaled_power` computes moments under scalar multiplication.
`matching_moment_rescale` removes a nonzero scalar from matching moments.
`normalized_four_moment_partner` constructs a bounded three-point law matching
four moments of a centered variable with second moment `1/n`.
-/

open MeasureTheory

namespace AnisotropicLocalLaws

theorem integral_scaled_power {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Y : Ω → ℝ) (c : ℝ) (j : ℕ) :
    (∫ ω, (c * Y ω)^j ∂μ) = c^j * ∫ ω, Y ω^j ∂μ := by
  simp only [mul_pow, integral_const_mul]

theorem matching_moment_rescale {Ω Λ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Λ]
    (μ : Measure Ω) (ν : Measure Λ) (Y : Ω → ℝ) (Z : Λ → ℝ)
    (c : ℝ) (hc : c ≠ 0) (j : ℕ)
    (h : (∫ i, Z i^j ∂ν) = ∫ ω, (c * Y ω)^j ∂μ) :
    (∫ i, (Z i / c)^j ∂ν) = ∫ ω, Y ω^j ∂μ := by
  simp_rw [div_eq_mul_inv, mul_comm (Z _) c⁻¹]
  rw [integral_scaled_power, h, integral_scaled_power]
  rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hc, one_pow, one_mul]

/-- A centred real variable with variance `1/n` and fourth moment at most `C/n^2`, `n > 0`, has a
partner law taking at most three values, with the same first four moments and absolute value
at most `2√(C/n)`. -/
theorem normalized_four_moment_partner
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (h : Ω → ℝ) (hh : AEStronglyMeasurable h μ)
    (hfour : Integrable (fun ω => h ω^4) μ)
    (n C : ℝ) (hn : 0 < n)
    (hmean : ∫ ω, h ω ∂μ = 0) (hvar : ∫ ω, h ω^2 ∂μ = 1/n)
    (hbound : (∫ ω, h ω^4 ∂μ) ≤ C/n^2) :
    ∃ p : PMF (Fin 3), ∃ Z : Fin 3 → ℝ,
      Measurable Z ∧ (∀ i, |Z i| ≤ 2*Real.sqrt (C/n)) ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ 4 →
        (∫ i, Z i^j ∂p.toMeasure) = ∫ ω, h ω^j ∂μ := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 hn
  have hs2 : (Real.sqrt n)^2 = n := Real.sq_sqrt hn.le
  have hs4 : (Real.sqrt n)^4 = n^2 := by nlinarith [sq_nonneg ((Real.sqrt n)^2-n)]
  have hY : AEStronglyMeasurable (fun ω => Real.sqrt n * h ω) μ := hh.const_mul _
  have hY4 : Integrable (fun ω => (Real.sqrt n * h ω)^4) μ := by
    simpa only [mul_pow] using hfour.const_mul ((Real.sqrt n)^4)
  have hYmean : (∫ ω, Real.sqrt n * h ω ∂μ) = 0 := by
    rw [integral_const_mul, hmean, mul_zero]
  have hYvar : (∫ ω, (Real.sqrt n * h ω)^2 ∂μ) = 1 := by
    rw [integral_scaled_power, hs2, hvar]
    field_simp
  have hYbound : (∫ ω, (Real.sqrt n * h ω)^4 ∂μ) ≤ C := by
    rw [integral_scaled_power, hs4]
    calc
      _ ≤ n^2 * (C/n^2) := mul_le_mul_of_nonneg_left hbound (sq_nonneg n)
      _ = C := by field_simp
  obtain ⟨p,Z,hZ,hZbound,h1,h2,h3,h4⟩ :=
    compact_four_moment_partner μ (fun ω => Real.sqrt n * h ω)
      hY hY4 hYmean hYvar C hYbound
  refine ⟨p,fun i => Z i / Real.sqrt n, hZ.div_const _, ?_, ?_⟩
  · intro i
    rw [abs_div, abs_of_pos hs]
    calc
      _ ≤ (2*Real.sqrt C)/Real.sqrt n := (div_le_div_iff_of_pos_right hs).2 (hZbound i)
      _ = 2*Real.sqrt (C/n) := by rw [Real.sqrt_div' C hn.le]; ring
  · intro j hj1 hj4
    apply matching_moment_rescale μ p.toMeasure h Z (Real.sqrt n) hs.ne' j
    interval_cases j
    · simpa only [pow_one] using h1
    · exact h2
    · exact h3
    · exact h4

end AnisotropicLocalLaws
