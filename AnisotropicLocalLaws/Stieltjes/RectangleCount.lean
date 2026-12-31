import AnisotropicLocalLaws.Stieltjes.IntervalMass

/-! # Counting estimates from rectangular contour integrals

`rect_im_le` bounds a horizontal transform integral by Cauchy’s theorem on a rectangle.
`arctan_profile_err` and `arctan_count_err` compare this integral with a tail mass.
`count_det` bounds the difference of two probability tail masses using transform estimates.
These are deterministic counting estimates of the type used by Pillai and Yin.
-/

open MeasureTheory Filter Set Topology
open AnisotropicLocalLaws.StieltjesTransform (stieltjes)

namespace AnisotropicLocalLaws

theorem line_im_pos (x : ℝ) {η : ℝ} (hη : 0 < η) : 0 < ((x : ℂ) + (η : ℂ) * Complex.I).im := by
  simpa using hη

/-- **Cauchy's theorem on `[E,b] × [r,1]`** for `D = S_μ - S_F` with `|D(x+iη)| ≤ W/η`. -/
theorem rect_im_le (μ F : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure F] {E b r W : ℝ}
    (hEb : E ≤ b) (hr : 0 < r) (hr1 : r ≤ 1)
    (hD : ∀ x ∈ Icc E b, ∀ η ∈ Icc r 1, ‖stieltjes μ ((x : ℂ) + (η : ℂ) * Complex.I) -
      stieltjes F ((x : ℂ) + (η : ℂ) * Complex.I)‖ ≤ W / η) :
    |(∫ x in E..b, (stieltjes μ ((x : ℂ) + (r : ℂ) * Complex.I)).im) -
      ∫ x in E..b, (stieltjes F ((x : ℂ) + (r : ℂ) * Complex.I)).im| ≤
      W * ((b - E) + 2 * Real.log (1 / r)) := by
  set D : ℂ → ℂ := fun z => stieltjes μ z - stieltjes F z with hDd
  have hdiff : DifferentiableOn ℂ D {z : ℂ | 0 < z.im} := fun z hz =>
    ((stieltjes_hasDerivAt μ hz).differentiableAt.sub
      (stieltjes_hasDerivAt F hz).differentiableAt).differentiableWithinAt
  have hc := Complex.integral_boundary_rect_eq_zero_of_differentiableOn D
    ((E : ℂ) + (r : ℂ) * Complex.I) ((b : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) (hdiff.mono (by
      intro z hz
      have h2 := hz.2
      simp only [mem_preimage, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add, uIcc_of_le hr1] at h2
      exact hr.trans_le h2.1))
  have re1 : ∀ x y : ℝ, ((x : ℂ) + (y : ℂ) * Complex.I).re = x := fun x y => by simp
  have im1 : ∀ x y : ℝ, ((x : ℂ) + (y : ℂ) * Complex.I).im = y := fun x y => by simp
  simp only [re1, im1] at hc
  have top : ‖∫ x in E..b, D ((x : ℂ) + ((1 : ℝ) : ℂ) * Complex.I)‖ ≤ W * (b - E) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := E) (b := b) (C := W)
      (f := fun x : ℝ => D ((x : ℂ) + ((1 : ℝ) : ℂ) * Complex.I)) fun x hx => by
        rw [uIoc_of_le hEb] at hx
        have := hD x ⟨hx.1.le, hx.2⟩ 1 ⟨hr1, le_rfl⟩
        rwa [div_one] at this
    rwa [abs_of_nonneg (sub_nonneg.mpr hEb)] at h
  have side : ∀ x ∈ Icc E b, ‖∫ y in r..1, D ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      W * Real.log (1 / r) := by
    intro x hx
    have hi : IntervalIntegrable (fun y : ℝ => W * y⁻¹) volume r 1 := by
      refine ContinuousOn.intervalIntegrable fun y hy => ?_
      rw [uIcc_of_le hr1] at hy
      exact (continuousAt_const.mul (continuousAt_inv₀ (hr.trans_le hy.1).ne')).continuousWithinAt
    refine (intervalIntegral.norm_integral_le_of_norm_le hr1 (Eventually.of_forall fun y hy => ?_)
      hi).trans (le_of_eq ?_)
    · rw [← div_eq_mul_inv]
      exact hD x hx y ⟨hy.1.le, hy.2⟩
    · rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hr one_pos]
  have hbot : ‖∫ x in E..b, D ((x : ℂ) + (r : ℂ) * Complex.I)‖ ≤
      W * ((b - E) + 2 * Real.log (1 / r)) := by
    have e1 : (∫ x in E..b, D ((x : ℂ) + (r : ℂ) * Complex.I)) =
        (∫ x in E..b, D ((x : ℂ) + ((1 : ℝ) : ℂ) * Complex.I)) -
          Complex.I • (∫ y in r..1, D ((b : ℂ) + (y : ℂ) * Complex.I)) +
          Complex.I • ∫ y in r..1, D ((E : ℂ) + (y : ℂ) * Complex.I) := by
      linear_combination hc
    have s1 := side b ⟨hEb, le_rfl⟩
    have s2 := side E ⟨le_rfl, hEb⟩
    rw [e1]
    refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
    rw [norm_smul, norm_smul, Complex.norm_I, one_mul, one_mul]
    linarith
  have hcont : ∀ (ν : Measure ℝ) [IsFiniteMeasure ν], IntervalIntegrable
      (fun x : ℝ => stieltjes ν ((x : ℂ) + (r : ℂ) * Complex.I)) volume E b := fun ν _ =>
    (Density.continuous_stieltjes_line ν r hr).intervalIntegrable E b
  have him : (∫ x in E..b, D ((x : ℂ) + (r : ℂ) * Complex.I)).im =
      (∫ x in E..b, (stieltjes μ ((x : ℂ) + (r : ℂ) * Complex.I)).im) -
        ∫ x in E..b, (stieltjes F ((x : ℂ) + (r : ℂ) * Complex.I)).im := by
    rw [← intervalIntegral.integral_sub (intervalIntegrable_im μ E b hr)
      (intervalIntegrable_im F E b hr)]
    have := (Complex.imCLM.intervalIntegral_comp_comm ((hcont μ).sub (hcont F))).symm
    simpa using this
  rw [← him]
  exact (Complex.abs_im_le_norm _).trans hbot

/-- `|arctan(s/r) - π/2| ≤ r/s` for `s, r > 0`. -/
theorem abs_arctan_sub_half_pi_le {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    |Real.arctan (s / r) - Real.pi / 2| ≤ r / s := by
  have h1 := Real.arctan_inv_of_pos (div_pos hs hr)
  rw [inv_div] at h1
  have h2 : 0 ≤ r / s := by positivity
  rw [abs_sub_comm, ← h1, abs_of_nonneg (Real.arctan_nonneg.mpr h2)]
  exact Real.arctan_le_self h2

theorem abs_arctan_sub_half_pi_le' {s : ℝ} (hs : 0 ≤ s) :
    |Real.arctan s - Real.pi / 2| ≤ Real.pi / 2 := by
  have h1 := Real.arctan_nonneg.mpr hs
  have h2 := Real.arctan_lt_pi_div_two s
  rw [abs_le]; constructor <;> linarith

/-- The arctan profile against `π 1[t ≥ E]`: the error is at most `r/d + r/ρ`, and `π/2` more
within `ρ` of `E`. -/
theorem arctan_profile_err {E b r d ρ t : ℝ} (hr : 0 < r) (hd : 0 < d) (hρ : 0 < ρ)
    (ht : t ≤ b - d) :
    |Real.arctan ((b - t) / r) - Real.arctan ((E - t) / r) -
      (Ici E).indicator (fun _ => Real.pi) t| ≤
      (r / d + r / ρ) + (Icc (E - ρ) (E + ρ)).indicator (fun _ => Real.pi / 2) t := by
  have h1 : |Real.arctan ((b - t) / r) - Real.pi / 2| ≤ r / d :=
    (abs_arctan_sub_half_pi_le (by linarith) hr).trans
      (div_le_div_of_nonneg_left hr.le hd (by linarith))
  -- the second error, `s = |t - E|`
  have key : ∀ s : ℝ, 0 ≤ s → s = |t - E| → |Real.arctan (s / r) - Real.pi / 2| ≤
      r / ρ + (Icc (E - ρ) (E + ρ)).indicator (fun _ => Real.pi / 2) t := by
    intro s hs hse
    by_cases hm : t ∈ Icc (E - ρ) (E + ρ)
    · rw [indicator_of_mem hm]
      have : 0 ≤ r / ρ := by positivity
      linarith [abs_arctan_sub_half_pi_le' (div_nonneg hs hr.le)]
    · rw [indicator_of_notMem hm, add_zero]
      have hs1 : ρ < s := by
        by_contra hc
        rw [hse, not_lt, abs_le] at hc
        exact hm ⟨by linarith [hc.1], by linarith [hc.2]⟩
      exact (abs_arctan_sub_half_pi_le (hρ.trans hs1) hr).trans
        (div_le_div_of_nonneg_left hr.le hρ hs1.le)
  rcases le_or_gt E t with h | h
  · have k := key (t - E) (by linarith) (abs_of_nonneg (by linarith)).symm
    have e1 : (E - t) / r = -((t - E) / r) := by ring
    rw [indicator_of_mem (mem_Ici.mpr h), e1, Real.arctan_neg]
    have e2 : Real.arctan ((b - t) / r) - -Real.arctan ((t - E) / r) - Real.pi =
        (Real.arctan ((b - t) / r) - Real.pi / 2) + (Real.arctan ((t - E) / r) - Real.pi / 2) := by
      ring
    rw [e2]
    linarith [abs_add_le (Real.arctan ((b - t) / r) - Real.pi / 2)
      (Real.arctan ((t - E) / r) - Real.pi / 2)]
  · have k := key (E - t) (by linarith) (by rw [abs_sub_comm, abs_of_pos (by linarith)])
    rw [indicator_of_notMem (notMem_Ici.mpr h), sub_zero]
    have e2 : Real.arctan ((b - t) / r) - Real.arctan ((E - t) / r) =
        (Real.arctan ((b - t) / r) - Real.pi / 2) - (Real.arctan ((E - t) / r) - Real.pi / 2) := by
      ring
    rw [e2]
    linarith [abs_sub (Real.arctan ((b - t) / r) - Real.pi / 2)
      (Real.arctan ((E - t) / r) - Real.pi / 2)]

/-- `∫_E^b Im S_ν(x+ir) dx` against `π ν([E,∞))`, for a probability measure `ν` carried by
`(-∞, b-d]`. -/
theorem arctan_count_err (ν : Measure ℝ) [IsProbabilityMeasure ν] {E b r d ρ : ℝ} (hr : 0 < r)
    (hd : 0 < d) (hρ : 0 < ρ) (hsupp : ∀ᵐ t ∂ν, t ≤ b - d) :
    |(∫ x in E..b, (stieltjes ν ((x : ℂ) + (r : ℂ) * Complex.I)).im) - Real.pi * ν.real (Ici E)| ≤
      (r / d + r / ρ) + Real.pi / 2 * ν.real (Icc (E - ρ) (E + ρ)) := by
  have hI := Density.interval_im ν r E b hr
  have hI' : (∫ x in E..b, (stieltjes ν ((x : ℂ) + (r : ℂ) * Complex.I)).im) =
      ∫ t, (Real.arctan ((b - t) / r) - Real.arctan ((E - t) / r)) ∂ν := hI
  have i1 : Integrable (fun t => Real.arctan ((b - t) / r) - Real.arctan ((E - t) / r)) ν := by
    refine Integrable.of_bound (C := Real.pi) (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs]
    exact Density.abs_arctan_sub_le _ _
  have i2 : Integrable ((Ici E).indicator (fun _ => Real.pi)) ν :=
    (integrable_const Real.pi).indicator measurableSet_Ici
  have i3 : Integrable ((Icc (E - ρ) (E + ρ)).indicator (fun _ => Real.pi / 2)) ν :=
    (integrable_const (Real.pi / 2)).indicator measurableSet_Icc
  have e2 : Real.pi * ν.real (Ici E) = ∫ t, (Ici E).indicator (fun _ => Real.pi) t ∂ν := by
    rw [integral_indicator_const _ measurableSet_Ici, smul_eq_mul, mul_comm]
  have e3 : (r / d + r / ρ) + Real.pi / 2 * ν.real (Icc (E - ρ) (E + ρ)) =
      ∫ t, ((r / d + r / ρ) + (Icc (E - ρ) (E + ρ)).indicator (fun _ => Real.pi / 2) t) ∂ν := by
    rw [integral_add (integrable_const _) i3, integral_indicator_const _ measurableSet_Icc,
      integral_const, probReal_univ, one_smul, smul_eq_mul, mul_comm (Real.pi / 2)]
  rw [hI', e2, ← integral_sub i1 i2, e3, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((integrable_const _).add i3) ?_
  filter_upwards [hsupp] with t ht
  exact arctan_profile_err hr hd hρ ht

/-- For probability measures carried below `b - d`, a transform difference
bounded by `U/η` on the stated rectangle and an imaginary-transform bound `M`
at height `η₀` give the displayed tail-mass estimate for `0 < r ≤ ρ ≤ η₀ ≤ 1`. -/
theorem count_det (μ F : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure F]
    {E b d r ρ η₀ U M : ℝ} (hEb : E ≤ b) (hd : 0 < d) (hr : 0 < r) (hrρ : r ≤ ρ) (hρ : ρ ≤ η₀)
    (hη₀ : η₀ ≤ 1) (hU : 0 ≤ U) (hM : 0 ≤ M)
    (hD : ∀ x ∈ Icc E b, ∀ η ∈ Icc η₀ 1, ‖stieltjes μ ((x : ℂ) + (η : ℂ) * Complex.I) -
      stieltjes F ((x : ℂ) + (η : ℂ) * Complex.I)‖ ≤ U / η)
    (hF : ∀ x ∈ Icc E b, (stieltjes F ((x : ℂ) + (η₀ : ℂ) * Complex.I)).im ≤ M)
    (hμs : ∀ᵐ t ∂μ, t ≤ b - d) (hFs : ∀ᵐ t ∂F, t ≤ b - d) :
    Real.pi * |μ.real (Ici E) - F.real (Ici E)| ≤
      (2 * U + 2 * M * η₀) * ((b - E) + 2 * Real.log (1 / r) + Real.pi) + 2 * (r / d + r / ρ) := by
  have hρ0 : 0 < ρ := hr.trans_le hrρ
  have h0 : 0 < η₀ := hρ0.trans_le hρ
  have hW : 0 ≤ 2 * U + 2 * M * η₀ := by positivity
  -- `Im S_μ` at height `η₀`
  have hμ0 : ∀ x ∈ Icc E b, (stieltjes μ ((x : ℂ) + (η₀ : ℂ) * Complex.I)).im ≤ M + U / η₀ := by
    intro x hx
    have h1 := (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans (hD x hx η₀ ⟨le_rfl, hη₀⟩))
    rw [Complex.sub_im] at h1
    linarith [hF x hx]
  -- all heights
  have hall : ∀ x ∈ Icc E b, ∀ η ∈ Icc r 1, ‖stieltjes μ ((x : ℂ) + (η : ℂ) * Complex.I) -
      stieltjes F ((x : ℂ) + (η : ℂ) * Complex.I)‖ ≤ (2 * U + 2 * M * η₀) / η := by
    intro x hx η hη
    have hη0 : 0 < η := hr.trans_le hη.1
    rcases le_or_gt η₀ η with h | h
    · refine (hD x hx η ⟨h, hη.2⟩).trans (div_le_div_of_nonneg_right ?_ hη0.le)
      nlinarith [mul_nonneg hM h0.le]
    · have v : ∀ (ν : Measure ℝ) [IsFiniteMeasure ν],
          ‖stieltjes ν ((x : ℂ) + (η : ℂ) * Complex.I) -
            stieltjes ν ((x : ℂ) + (η₀ : ℂ) * Complex.I)‖ ≤
          (η₀ - η) / η * (stieltjes ν ((x : ℂ) + (η₀ : ℂ) * Complex.I)).im := by
        intro ν _
        have := norm_stieltjes_vert_le ν (z := (x : ℂ) + (η : ℂ) * Complex.I)
          (z' := (x : ℂ) + (η₀ : ℂ) * Complex.I) (by simp) (line_im_pos x hη0) (by simpa using h.le)
        simpa using this
      have a1 := v μ
      have a2 := v F
      have a3 := hD x hx η₀ ⟨le_rfl, hη₀⟩
      have hq : 0 ≤ (η₀ - η) / η := div_nonneg (by linarith) hη0.le
      have b1 := a1.trans (mul_le_mul_of_nonneg_left (hμ0 x hx) hq)
      have b2 := a2.trans (mul_le_mul_of_nonneg_left (hF x hx) hq)
      have tri : ‖stieltjes μ ((x : ℂ) + (η : ℂ) * Complex.I) -
          stieltjes F ((x : ℂ) + (η : ℂ) * Complex.I)‖ ≤
          (η₀ - η) / η * (M + U / η₀) + U / η₀ + (η₀ - η) / η * M := by
        have e : stieltjes μ ((x : ℂ) + (η : ℂ) * Complex.I) -
            stieltjes F ((x : ℂ) + (η : ℂ) * Complex.I) =
            (stieltjes μ ((x : ℂ) + (η : ℂ) * Complex.I) -
              stieltjes μ ((x : ℂ) + (η₀ : ℂ) * Complex.I)) +
            (stieltjes μ ((x : ℂ) + (η₀ : ℂ) * Complex.I) -
              stieltjes F ((x : ℂ) + (η₀ : ℂ) * Complex.I)) -
            (stieltjes F ((x : ℂ) + (η : ℂ) * Complex.I) -
              stieltjes F ((x : ℂ) + (η₀ : ℂ) * Complex.I)) := by ring
        rw [e]
        exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add b1 a3)) b2)
      refine tri.trans ?_
      have e : (η₀ - η) / η * (M + U / η₀) + U / η₀ + (η₀ - η) / η * M =
          (U + 2 * M * (η₀ - η)) / η := by field_simp; ring
      rw [e]
      refine div_le_div_of_nonneg_right ?_ hη0.le
      nlinarith [mul_nonneg hM hη0.le]
  -- the mass near `E`
  have hloc : ∀ (ν : Measure ℝ) [IsFiniteMeasure ν] (V : ℝ),
      (stieltjes ν ((E : ℂ) + (η₀ : ℂ) * Complex.I)).im ≤ V →
      ν.real (Icc (E - ρ) (E + ρ)) ≤ 2 * (η₀ * V) := by
    intro ν _ V hV
    have h1 := mass_near_le ν E hρ0
    have h2 := mul_im_stieltjes_le ν (z := (E : ℂ) + (ρ : ℂ) * Complex.I)
      (z' := (E : ℂ) + (η₀ : ℂ) * Complex.I) (by simp) (line_im_pos E hρ0) (by simpa using hρ)
    have im1 : ∀ x y : ℝ, ((x : ℂ) + (y : ℂ) * Complex.I).im = y := fun x y => by simp
    rw [im1, im1] at h2
    linarith [mul_le_mul_of_nonneg_left hV h0.le]
  have hE : E ∈ Icc E b := ⟨le_rfl, hEb⟩
  have l1 : μ.real (Icc (E - ρ) (E + ρ)) ≤ 2 * U + 2 * M * η₀ := by
    refine (hloc μ _ (hμ0 E hE)).trans (le_of_eq ?_)
    field_simp
    ring
  have l2 : F.real (Icc (E - ρ) (E + ρ)) ≤ 2 * U + 2 * M * η₀ := by
    have := hloc F _ (hF E hE)
    nlinarith
  have r1 := rect_im_le μ F hEb hr (hrρ.trans (hρ.trans hη₀)) hall
  have r2 := arctan_count_err μ (E := E) hr hd hρ0 hμs
  have r3 := arctan_count_err F (E := E) hr hd hρ0 hFs
  have hpi := Real.pi_pos
  have k1 := mul_le_mul_of_nonneg_left l1 (by positivity : 0 ≤ Real.pi / 2)
  have k2 := mul_le_mul_of_nonneg_left l2 (by positivity : 0 ≤ Real.pi / 2)
  have e : Real.pi * |μ.real (Ici E) - F.real (Ici E)| =
      |Real.pi * μ.real (Ici E) - Real.pi * F.real (Ici E)| := by
    rw [← mul_sub, abs_mul, abs_of_pos hpi]
  rw [e]
  rw [abs_le] at r1 r2 r3 ⊢
  constructor <;> nlinarith [r1.1, r1.2, r2.1, r2.2, r3.1, r3.2]

end AnisotropicLocalLaws
