import AnisotropicLocalLaws.Eigenvalues.AtomGap

/-! # Derivatives and height comparisons for Stieltjes transforms

`stieltjes_hasDerivAt` differentiates the transform of a finite real measure.
`norm_stieltjes_deriv_le` bounds its derivative by its imaginary part divided by height.
`mul_im_stieltjes_le` and `im_stieltjes_div_le` compare imaginary parts at different heights.
The remaining estimates give vertical increments and regularity away from the support.
-/

open MeasureTheory Filter Set Topology
open AnisotropicLocalLaws.StieltjesTransform (stieltjes)

namespace AnisotropicLocalLaws

variable (ν : Measure ℝ) [IsFiniteMeasure ν] {z z' : ℂ}

theorem normSq_ofReal_sub (t : ℝ) (z : ℂ) :
    Complex.normSq ((t : ℂ) - z) = (t - z.re) ^ 2 + z.im ^ 2 := by
  rw [Complex.normSq_apply]
  simp
  ring

theorem integrable_sq_kernel (x : ℝ) {η : ℝ} (hη : 0 < η) :
    Integrable (fun t : ℝ => ((t - x) ^ 2 + η ^ 2)⁻¹) ν := by
  refine Integrable.of_bound (C := (η ^ 2)⁻¹) ?_ (Eventually.of_forall fun t => ?_)
  · exact (Continuous.inv₀ (by fun_prop) fun t => by positivity).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by positivity)]
    exact inv_anti₀ (by positivity) (by nlinarith [sq_nonneg (t - x)])

/-- `Im S(z) = η ∫ ((t - x)² + η²)⁻¹ ν(dt)` for `z = x + iη`. -/
theorem stieltjes_im_eq (hz : 0 < z.im) :
    (stieltjes ν z).im = z.im * ∫ t : ℝ, ((t - z.re) ^ 2 + z.im ^ 2)⁻¹ ∂ν := by
  rw [StieltjesTransform.im_stieltjes ν hz, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [normSq_ofReal_sub, div_eq_mul_inv]

/-- `Im S(z)/η = ∫ ((t - x)² + η²)⁻¹ ν(dt)`. -/
theorem stieltjes_im_div_eq (hz : 0 < z.im) :
    (stieltjes ν z).im / z.im = ∫ t : ℝ, ((t - z.re) ^ 2 + z.im ^ 2)⁻¹ ∂ν := by
  rw [stieltjes_im_eq ν hz, mul_div_cancel_left₀ _ hz.ne']

theorem stieltjes_im_nonneg (hz : 0 < z.im) : 0 ≤ (stieltjes ν z).im := by
  rw [stieltjes_im_eq ν hz]
  exact mul_nonneg hz.le (integral_nonneg fun t => by positivity)

/-- **`η ↦ η Im S(x + iη)` is nondecreasing.** -/
theorem mul_im_stieltjes_le (hre : z.re = z'.re) (hz : 0 < z.im) (hzz : z.im ≤ z'.im) :
    z.im * (stieltjes ν z).im ≤ z'.im * (stieltjes ν z').im := by
  have hz' := hz.trans_le hzz
  rw [stieltjes_im_eq ν hz, stieltjes_im_eq ν hz', ← mul_assoc, ← mul_assoc,
    ← integral_const_mul, ← integral_const_mul, hre]
  refine integral_mono ((integrable_sq_kernel ν _ hz).const_mul _)
    ((integrable_sq_kernel ν _ hz').const_mul _) fun t => ?_
  simp only [← div_eq_mul_inv]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : z.im * z.im ≤ z'.im * z'.im := mul_self_le_mul_self hz.le hzz
  nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg (t - z'.re))]

/-- **`η ↦ Im S(x + iη)/η` is nonincreasing.** -/
theorem im_stieltjes_div_le (hre : z.re = z'.re) (hz : 0 < z.im) (hzz : z.im ≤ z'.im) :
    (stieltjes ν z').im / z'.im ≤ (stieltjes ν z).im / z.im := by
  have hz' := hz.trans_le hzz
  rw [stieltjes_im_div_eq ν hz, stieltjes_im_div_eq ν hz', hre]
  refine integral_mono (integrable_sq_kernel ν _ hz') (integrable_sq_kernel ν _ hz) fun t => ?_
  exact inv_anti₀ (by positivity) (by nlinarith)

/-- `S'(z) = ∫ (t - z)⁻² ν(dt)` on the upper half plane. -/
theorem stieltjes_hasDerivAt (hz : 0 < z.im) :
    HasDerivAt (stieltjes ν) (∫ t : ℝ, (((t : ℂ) - z)⁻¹) ^ 2 ∂ν) z := by
  have h := MeasureTheory.hasDerivAt_resolventTransform (𝕜 := ℝ) (μ := ν) z
    (StieltjesTransform.upperHalfPlane_subset_compl_image ν hz)
  rw [← StieltjesTransform.stieltjes_eq_resolventTransform_fun] at h
  convert h using 4 with t
  rw [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap]

/-- **`|S'(z)| ≤ Im S(z)/Im z`** on the upper half plane. -/
theorem norm_stieltjes_deriv_le (hz : 0 < z.im) :
    ‖deriv (stieltjes ν) z‖ ≤ (stieltjes ν z).im / z.im := by
  rw [(stieltjes_hasDerivAt ν hz).deriv, stieltjes_im_div_eq ν hz]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [norm_pow, norm_inv, inv_pow, Complex.sq_norm, normSq_ofReal_sub]

/-- `Im S(z) ≤ ν(ℝ)/Im z`. -/
theorem im_stieltjes_le_mass (hz : 0 < z.im) : (stieltjes ν z).im ≤ ν.real univ / z.im :=
  (Complex.im_le_norm _).trans (StieltjesTransform.norm_stieltjes_le ν hz)

/-- `|S'(z)| ≤ ν(ℝ)/(Im z)²`. -/
theorem norm_stieltjes_deriv_le_mass (hz : 0 < z.im) :
    ‖deriv (stieltjes ν) z‖ ≤ ν.real univ / z.im ^ 2 := by
  refine (norm_stieltjes_deriv_le ν hz).trans ?_
  rw [pow_two, ← div_div]
  exact div_le_div_of_nonneg_right (im_stieltjes_le_mass ν hz) hz.le

/-- **The increment on a vertical segment**: for `z = x + iη`, `z' = x + iη'`, `0 < η ≤ η'`,
`|S(z) - S(z')| ≤ ((η' - η)/η) Im S(z')`. This is the integrated form of the derivative bound and of
the monotonicity of `η Im S`. -/
theorem norm_stieltjes_vert_le (hre : z.re = z'.re) (hz : 0 < z.im) (hzz : z.im ≤ z'.im) :
    ‖stieltjes ν z - stieltjes ν z'‖ ≤ (z'.im - z.im) / z.im * (stieltjes ν z').im := by
  have hz' := hz.trans_le hzz
  have hd : z - z' = ((z.im - z'.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hre]
  have hdn : ‖z - z'‖ = z'.im - z.im := by
    rw [hd, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
      abs_of_nonneg (by linarith)]
  rw [StieltjesTransform.stieltjes_apply, StieltjesTransform.stieltjes_apply,
    ← integral_sub (StieltjesTransform.integrable_stieltjesKernel ν hz)
      (StieltjesTransform.integrable_stieltjesKernel ν hz'),
    ← StieltjesTransform.stieltjes_apply, stieltjes_im_eq ν hz', ← mul_assoc, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((integrable_sq_kernel ν _ hz').const_mul _)
    (Eventually.of_forall fun t => ?_)
  have n1 := StieltjesTransform.stieltjesKernel_ne_zero hz t
  have n2 := StieltjesTransform.stieltjesKernel_ne_zero hz' t
  have a0 : 0 < ‖(t : ℂ) - z‖ := norm_pos_iff.mpr n1
  have b0 : 0 < ‖(t : ℂ) - z'‖ := norm_pos_iff.mpr n2
  have a1 : z.im ≤ ‖(t : ℂ) - z‖ := StieltjesTransform.im_le_norm_ofReal_sub hz.le t
  have b1 : ‖(t : ℂ) - z'‖ ≤ ‖(t : ℂ) - z‖ + (z'.im - z.im) := by
    have := norm_add_le ((t : ℂ) - z) (z - z')
    rwa [sub_add_sub_cancel, hdn] at this
  have e : ((t : ℂ) - z)⁻¹ - ((t : ℂ) - z')⁻¹ =
      (z - z') * (((t : ℂ) - z)⁻¹ * ((t : ℂ) - z')⁻¹) := by
    field_simp; ring
  rw [e, norm_mul, norm_mul, norm_inv, norm_inv, hdn, ← normSq_ofReal_sub, Complex.normSq_eq_norm_sq]
  generalize ‖(t : ℂ) - z‖ = a at *
  generalize ‖(t : ℂ) - z'‖ = b at *
  have hs : 0 ≤ z'.im - z.im := by linarith
  have key : b * z.im ≤ a * z'.im := by nlinarith [mul_le_mul_of_nonneg_right a1 hs]
  have h1 : a⁻¹ * b⁻¹ ≤ z'.im / z.im * (b ^ 2)⁻¹ := by
    rw [← mul_inv, div_mul_eq_mul_div, ← div_eq_mul_inv, inv_eq_one_div, div_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right key b0.le]
  calc _ ≤ (z'.im - z.im) * (z'.im / z.im * (b ^ 2)⁻¹) := mul_le_mul_of_nonneg_left h1 hs
    _ = _ := by ring

/-! ### Off the support -/

omit [IsFiniteMeasure ν] in
/-- At every real argument, the complex Stieltjes transform equals
the complex embedding of the real transform `stj`. -/
theorem stieltjes_ofReal_eq_stj (x : ℝ) : stieltjes ν (x : ℂ) = (stj ν x : ℂ) := by
  rw [StieltjesTransform.stieltjes_apply, stj, ← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  push_cast
  rfl

/-- If `ν` is carried at distance `d` from the real point `E`, then `S` is holomorphic on the disk
of radius `d` around `E`. -/
theorem stieltjes_differentiableOn_ball {E d : ℝ} (h : ∀ᵐ t ∂ν, d ≤ |t - E|) :
    DifferentiableOn ℂ (stieltjes ν) (Metric.ball (E : ℂ) d) := by
  intro w hw
  have hcl : IsClosed {t : ℝ | d ≤ |t - E|} := isClosed_le continuous_const (by fun_prop)
  have hs : ν.support ⊆ {t : ℝ | d ≤ |t - E|} := Measure.support_subset_of_isClosed hcl h
  have hnot : w ∉ algebraMap ℝ ℂ '' ν.support := by
    rintro ⟨t, ht, rfl⟩
    have h1 : d ≤ |t - E| := hs ht
    rw [Metric.mem_ball, Complex.coe_algebraMap, dist_eq_norm, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs] at hw
    linarith
  rw [StieltjesTransform.stieltjes_eq_resolventTransform_fun]
  exact (MeasureTheory.hasDerivAt_resolventTransform (𝕜 := ℝ) (μ := ν) w
    hnot).differentiableAt.differentiableWithinAt

/-- If `ν` is carried at distance `d > 0` from `E`, then `S(E + iη) → stj ν E` as `η ↓ 0`. -/
theorem stieltjes_tendsto_off {E d : ℝ} (hd : 0 < d) (h : ∀ᵐ t ∂ν, d ≤ |t - E|) :
    Tendsto (fun η : ℝ => stieltjes ν ⟨E, η⟩) (𝓝[>] 0) (𝓝 (stj ν E : ℂ)) := by
  have hc : ContinuousAt (stieltjes ν) (E : ℂ) :=
    ((stieltjes_differentiableOn_ball ν h).differentiableAt
      (Metric.ball_mem_nhds _ hd)).continuousAt
  have hl : Tendsto (fun η : ℝ => (⟨E, η⟩ : ℂ)) (𝓝[>] 0) (𝓝 (E : ℂ)) := by
    have h1 : Continuous fun η : ℝ => (⟨E, η⟩ : ℂ) :=
      Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)
    exact tendsto_nhdsWithin_of_tendsto_nhds (h1.tendsto 0)
  rw [← stieltjes_ofReal_eq_stj]
  exact hc.tendsto.comp hl

end AnisotropicLocalLaws
