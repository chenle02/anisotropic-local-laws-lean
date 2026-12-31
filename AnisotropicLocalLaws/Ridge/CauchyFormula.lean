import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-! # Weighted Cauchy estimates

`weighted_cauchy` expresses an analytic function at zero by a weighted circle integral.
`norm_le_weighted_integral` bounds its modulus using the sine weight.
`volume_sin_lt_le` bounds the measure of small angles, and `norm_center_le` combines
bounds on the whole circle and on the angles where the sine is large.
-/

open MeasureTheory Set Metric
open scoped Real Interval

namespace AnisotropicLocalLaws

/-- `|1 - z²/r²| = 2|sin θ|` at `z = r e^{iθ}`. -/
theorem norm_weight {r : ℝ} (hr : r ≠ 0) (θ : ℝ) :
    ‖1 - circleMap 0 r θ ^ 2 / (r : ℂ) ^ 2‖ = 2 * |Real.sin θ| := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have h1 : 1 - circleMap 0 r θ ^ 2 / (r : ℂ) ^ 2 =
      -(2 * (Real.sin θ : ℂ) * Complex.I) * Complex.exp (θ * Complex.I) := by
    have h2 : circleMap 0 r θ ^ 2 / (r : ℂ) ^ 2 = Complex.exp (θ * Complex.I) ^ 2 := by
      simp only [circleMap, zero_add]
      field_simp
    have h3 : (Complex.sin θ) ^ 2 + (Complex.cos θ) ^ 2 = 1 := Complex.sin_sq_add_cos_sq _
    rw [h2, Complex.exp_mul_I, Complex.ofReal_sin]
    linear_combination (-1 : ℂ) * h3 + (Complex.sin θ) ^ 2 * Complex.I_sq
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_neg, norm_mul, norm_mul,
    Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
  simp

/-- For f analytic on `|z| < R` and `0 < r < R`,
`f(0) = (2πi)⁻¹ ∮_{|z| = r} f(z) (1 - z²/r²) dz/z`. -/
theorem weighted_cauchy {f : ℂ → ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hf : DifferentiableOn ℂ f (ball 0 R)) :
    f 0 = (2 * π * Complex.I : ℂ)⁻¹ *
      ∮ z in C(0, r), f z * (1 - z ^ 2 / (r : ℂ) ^ 2) / z := by
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 R := closedBall_subset_ball hrR
  have hg : DifferentiableOn ℂ (fun z => f z * (1 - z ^ 2 / (r : ℂ) ^ 2)) (closedBall 0 r) :=
    (hf.mono hsub).mul (by fun_prop)
  have h := (hg.mono (closure_ball (0 : ℂ) hr.ne').subset).diffContOnCl
    |>.two_pi_i_inv_smul_circleIntegral_sub_inv_smul (mem_ball_self hr)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero, mul_one,
    smul_eq_mul] at h
  rw [← h]
  congr 1
  refine circleIntegral.integral_congr hr.le fun z _ => ?_
  exact (div_eq_inv_mul _ _).symm

/-- For f analytic on a disk containing the circle of positive radius r,
`|f(0)| ≤ π⁻¹ ∫₀^{2π} |f(r e^{iθ})| |sin θ| dθ`. -/
theorem norm_le_weighted_integral {f : ℂ → ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hf : DifferentiableOn ℂ f (ball 0 R)) :
    ‖f 0‖ ≤ π⁻¹ * ∫ θ in (0 : ℝ)..2 * π, ‖f (circleMap 0 r θ)‖ * |Real.sin θ| := by
  have h := weighted_cauchy hr hrR hf
  have h2 : ‖∮ z in C(0, r), f z * (1 - z ^ 2 / (r : ℂ) ^ 2) / z‖ ≤
      ∫ θ in (0 : ℝ)..2 * π, 2 * (‖f (circleMap 0 r θ)‖ * |Real.sin θ|) := by
    rw [circleIntegral]
    refine (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le).trans
      (le_of_eq (intervalIntegral.integral_congr fun θ _ => ?_))
    have h0 : circleMap 0 r θ ≠ 0 := circleMap_ne_center hr.ne'
    have h3 : ‖circleMap 0 r θ‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    simp only [deriv_circleMap, smul_eq_mul, norm_mul, norm_div, Complex.norm_I, mul_one,
      norm_weight hr.ne']
    field_simp
  rw [h, norm_mul]
  have h4 : ‖(2 * π * Complex.I : ℂ)⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    simp
  rw [intervalIntegral.integral_const_mul] at h2
  rw [h4]
  calc _ ≤ (2 * π)⁻¹ * (2 * ∫ θ in (0 : ℝ)..2 * π, ‖f (circleMap 0 r θ)‖ * |Real.sin θ|) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by field_simp

/-- Near the real axis: `|sin θ| < s` with `θ ∈ (0, 2π]` forces `θ` to be within `πs/2` of `0`, `π`
or `2π`. -/
theorem sin_lt_subset (s : ℝ) :
    {θ | |Real.sin θ| < s} ∩ Ioc 0 (2 * π) ⊆
      Icc 0 (π / 2 * s) ∪ Icc (π - π / 2 * s) (π + π / 2 * s) ∪
        Icc (2 * π - π / 2 * s) (2 * π) := by
  rintro θ ⟨h1, h2, h3⟩
  have hπ := Real.pi_pos
  have key : ∀ x : ℝ, 0 ≤ x → x ≤ π / 2 → |Real.sin θ| = Real.sin x → x ≤ π / 2 * s := by
    intro x hx hx' he
    have h4 := Real.mul_le_sin hx hx'
    have h5 : 2 / π * x < s := h4.trans_lt (he ▸ h1)
    rw [div_mul_eq_mul_div, div_lt_iff₀ hπ] at h5
    linarith
  rcases le_total θ (π / 2) with a | a
  · exact Or.inl (Or.inl ⟨h2.le, key θ h2.le a
      (abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h2.le (by linarith)))⟩)
  rcases le_total θ π with b | b
  · have := key (π - θ) (by linarith) (by linarith) (by
      rw [Real.sin_pi_sub, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h2.le b)])
    exact Or.inl (Or.inr ⟨by linarith, by linarith⟩)
  have e : |Real.sin θ| = Real.sin (θ - π) := by
    have h0 : 0 ≤ Real.sin (θ - π) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at h0 ⊢
    exact abs_of_nonpos (by linarith)
  rcases le_total θ (π + π / 2) with c | c
  · have := key (θ - π) (by linarith) (by linarith) e
    exact Or.inl (Or.inr ⟨by linarith, by linarith⟩)
  · have := key (2 * π - θ) (by linarith) (by linarith) (by
      rw [e, ← Real.sin_pi_sub (θ - π)]; congr 1; ring)
    exact Or.inr ⟨by linarith, h3⟩

/-- For nonnegative s, the angles in `(0, 2π]` with `|sin θ| < s`
have measure at most `2πs`. -/
theorem volume_sin_lt_le {s : ℝ} (hs : 0 ≤ s) :
    volume.real ({θ | |Real.sin θ| < s} ∩ Ioc 0 (2 * π)) ≤ 2 * π * s := by
  have hπ := Real.pi_pos
  have h0 : 0 ≤ π / 2 * s := by positivity
  refine (measureReal_mono (sin_lt_subset s) (by simp)).trans ?_
  refine (measureReal_union_le _ _).trans ?_
  refine (add_le_add (measureReal_union_le _ _) le_rfl).trans ?_
  rw [Real.volume_real_Icc_of_le (by linarith), Real.volume_real_Icc_of_le (by linarith),
    Real.volume_real_Icc_of_le (by linarith)]
  linarith

/-- If f is analytic on a disk containing the circle of radius r, `|f| ≤ C` there,
and `|f(r e^{iθ})| |sin θ| ≤ D` when `|sin θ| ≥ s`, then `|f(0)| ≤ 2D + 2Cs²`,
provided s and D are nonnegative. -/
theorem norm_center_le {f : ℂ → ℂ} {r R C D s : ℝ} (hr : 0 < r) (hrR : r < R)
    (hf : DifferentiableOn ℂ f (ball 0 R)) (hs : 0 ≤ s) (hD : 0 ≤ D)
    (hC : ∀ θ : ℝ, ‖f (circleMap 0 r θ)‖ ≤ C)
    (hfD : ∀ θ : ℝ, s ≤ |Real.sin θ| → ‖f (circleMap 0 r θ)‖ * |Real.sin θ| ≤ D) :
    ‖f 0‖ ≤ 2 * D + 2 * C * s ^ 2 := by
  have hπ := Real.pi_pos
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set T : Set ℝ := {θ | |Real.sin θ| < s} with hT
  have hTm : MeasurableSet T :=
    measurableSet_lt (Real.continuous_sin.abs.measurable) measurable_const
  have hcont : Continuous fun θ : ℝ => ‖f (circleMap 0 r θ)‖ * |Real.sin θ| := by
    refine Continuous.mul ?_ Real.continuous_sin.abs
    refine (hf.continuousOn.comp_continuous (continuous_circleMap 0 r) fun θ => ?_).norm
    rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr]; exact hrR
  have hfin : volume (T ∩ Ioc 0 (2 * π)) ≠ ⊤ :=
    ((measure_mono inter_subset_right).trans_lt measure_Ioc_lt_top).ne
  have h1 : ∫ θ in (0 : ℝ)..2 * π, ‖f (circleMap 0 r θ)‖ * |Real.sin θ| ≤
      ∫ θ in Ioc 0 (2 * π), (D + T.indicator (fun _ => C * s) θ) := by
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
    refine integral_mono (hcont.integrableOn_Ioc)
      ((integrable_const D).add ((integrable_const (C * s)).indicator hTm)) fun θ => ?_
    by_cases hθ : θ ∈ T
    · have h2 : ‖f (circleMap 0 r θ)‖ * |Real.sin θ| ≤ C * s :=
        mul_le_mul (hC θ) (le_of_lt hθ) (abs_nonneg _) hC0
      simp only [indicator_of_mem hθ]
      linarith
    · simp only [indicator_of_notMem hθ, add_zero]
      exact hfD θ (not_lt.mp hθ)
  have h2 : ∫ θ in Ioc 0 (2 * π), (D + T.indicator (fun _ => C * s) θ) =
      2 * π * D + volume.real (T ∩ Ioc 0 (2 * π)) * (C * s) := by
    rw [integral_add (integrable_const D) ((integrable_const (C * s)).indicator hTm),
      integral_indicator hTm, setIntegral_const, setIntegral_const]
    simp [measureReal_restrict_apply hTm, hπ.le]
  have h3 := mul_le_mul_of_nonneg_right (volume_sin_lt_le hs) (mul_nonneg hC0 hs)
  calc ‖f 0‖ ≤ π⁻¹ * (2 * π * D + 2 * π * s * (C * s)) :=
        (norm_le_weighted_integral hr hrR hf).trans
          (mul_le_mul_of_nonneg_left (by rw [h2] at h1; linarith) (by positivity))
    _ = _ := by field_simp

end AnisotropicLocalLaws
