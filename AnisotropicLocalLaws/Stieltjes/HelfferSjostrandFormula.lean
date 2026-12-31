import AnisotropicLocalLaws.Stieltjes.HorizontalIntegrals

/-! # The Helffer-Sjostrand formula along horizontal lines

`tendsto_lineInt_im` recovers the integral of a compactly supported continuous test.
`hsPsi` combines a horizontal integral and its first-derivative correction.
`hasDerivAt_hsPsi` computes its height derivative.
`hs_formula` expresses a difference of measure integrals by a boundary term and a height integral.
-/

open MeasureTheory Filter Set Topology
open AnisotropicLocalLaws.StieltjesTransform (stieltjes)

namespace AnisotropicLocalLaws

theorem halfPlaneBd_stieltjes (μ : Measure ℝ) [IsFiniteMeasure μ] :
    HalfPlaneBd (stieltjes μ) (μ.real univ) :=
  ⟨fun _ hz => (stieltjes_hasDerivAt μ hz).differentiableAt,
    fun _ hz => StieltjesTransform.norm_stieltjes_le μ hz,
    fun _ hz => norm_stieltjes_deriv_le_mass μ hz⟩

section Limits
variable (μ : Measure ℝ) [IsFiniteMeasure μ] {g : ℝ → ℝ}

/-- Stieltjes inversion for a continuous test function: `∫ g(x) Im S(x + iη) dx → π ∫ g dμ`. -/
theorem tendsto_lineInt_im (hg : Continuous g) (hgs : HasCompactSupport g) :
    Tendsto (fun η : ℝ => (lineInt (stieltjes μ) g η).im) (𝓝[>] 0) (𝓝 (Real.pi * ∫ x, g x ∂μ)) := by
  have hgi : Integrable g := hg.integrable_of_hasCompactSupport hgs
  obtain ⟨C, hC⟩ := hgs.exists_bound_of_continuous hg
  have h1 := ((CauchyTransform.tendsto_integral_poissonConvolution_measure (ν := μ) hgi hg
    (C := C) (fun y => by simpa using hC y)).comp tendsto_inv_nhdsGT_zero).const_mul Real.pi
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  have hη : 0 < η := hη
  simp only [Function.comp]
  rw [CauchyTransform.integral_poissonConvolution_eq_integral_im_cauchy hg hgi (inv_pos.2 hη) μ,
    lineInt_im (halfPlaneBd_stieltjes μ) hg hgs hη, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hπ := Real.pi_ne_zero
  simp only [CauchyTransform.cauchy_eq_neg_stieltjes, Complex.neg_im, inv_inv]
  field_simp

theorem tendsto_mul_stieltjes_re (x : ℝ) :
    Tendsto (fun η : ℝ => η * (stieltjes μ ⟨x, η⟩).re) (𝓝[>] 0) (𝓝 0) := by
  have e : ∀ η : ℝ, 0 < η → η * (stieltjes μ ⟨x, η⟩).re =
      ∫ t : ℝ, η * ((t - x) / ((t - x) ^ 2 + η ^ 2)) ∂μ := by
    intro η hη
    have hz : 0 < (⟨x, η⟩ : ℂ).im := hη
    have e1 : ∫ t : ℝ, (((t : ℂ) - ⟨x, η⟩)⁻¹).re ∂μ = (∫ t : ℝ, ((t : ℂ) - ⟨x, η⟩)⁻¹ ∂μ).re :=
      integral_re (𝕜 := ℂ) (StieltjesTransform.integrable_stieltjesKernel μ hz)
    rw [StieltjesTransform.stieltjes_apply, ← e1, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [Complex.inv_re, normSq_ofReal_sub, Complex.sub_re, Complex.ofReal_re]
  have h0 : Tendsto (fun η : ℝ => ∫ t : ℝ, η * ((t - x) / ((t - x) ^ 2 + η ^ 2)) ∂μ) (𝓝[>] 0)
      (𝓝 (∫ _t : ℝ, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ ?_
      (integrable_const _) ?_
    · refine Eventually.of_forall fun η => Measurable.aestronglyMeasurable ?_
      fun_prop
    · filter_upwards [self_mem_nhdsWithin] with η hη
      have hη : 0 < η := hη
      refine Eventually.of_forall fun t => ?_
      rw [Real.norm_eq_abs, ← mul_div_assoc, abs_div, abs_mul, abs_of_pos hη,
        abs_of_pos (by positivity : 0 < (t - x) ^ 2 + η ^ 2), div_le_one (by positivity)]
      nlinarith [sq_nonneg (|t - x| - η), sq_abs (t - x), abs_nonneg (t - x)]
    · refine Eventually.of_forall fun t => tendsto_nhdsWithin_of_tendsto_nhds ?_
      by_cases ht : t - x = 0
      · simp [ht]
      · have hc : ContinuousAt (fun η : ℝ => η * ((t - x) / ((t - x) ^ 2 + η ^ 2))) 0 := by
          refine continuousAt_id.mul (continuousAt_const.div (by fun_prop) ?_)
          positivity
        simpa using hc.tendsto
  rw [integral_zero] at h0
  refine h0.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact (e η hη).symm

theorem tendsto_mul_lineInt_re (hg : Continuous g) (hgs : HasCompactSupport g) :
    Tendsto (fun η : ℝ => η * (lineInt (stieltjes μ) g η).re) (𝓝[>] 0) (𝓝 0) := by
  have h := halfPlaneBd_stieltjes μ
  have hgi : Integrable g := hg.integrable_of_hasCompactSupport hgs
  have h0 : Tendsto (fun η : ℝ => ∫ x : ℝ, g x * (η * (stieltjes μ ⟨x, η⟩).re)) (𝓝[>] 0)
      (𝓝 (∫ x : ℝ, g x * 0)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => |g x| * μ.real univ) ?_ ?_
      (hgi.abs.mul_const _) ?_
    · filter_upwards [self_mem_nhdsWithin] with η hη
      exact (hg.mul (continuous_const.mul
        (Complex.continuous_re.comp (h.continuous_line hη)))).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with η hη
      have hη : 0 < η := hη
      refine Eventually.of_forall fun x => ?_
      have h1 := (Complex.abs_re_le_norm _).trans (h.bd ⟨x, η⟩ hη)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hη]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc η * |(stieltjes μ ⟨x, η⟩).re| ≤ η * (μ.real univ / η) :=
            mul_le_mul_of_nonneg_left h1 hη.le
        _ = _ := mul_div_cancel₀ _ hη.ne'
    · exact Eventually.of_forall fun x => (tendsto_mul_stieltjes_re μ x).const_mul _
  simp only [mul_zero, integral_zero] at h0
  refine h0.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  rw [lineInt_re h hg hgs hη, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => by ring)

end Limits

section Formula
variable {s : ℂ → ℂ} {M : ℝ} {g G : ℝ → ℝ}

theorem hasDerivAt_lineInt_im (h : HalfPlaneBd s M) (hG : ContDiff ℝ 1 G)
    (hGs : HasCompactSupport G) {η : ℝ} (hη : 0 < η) :
    HasDerivAt (fun η => (lineInt s G η).im) (-(lineInt s (deriv G) η).re) η := by
  have h1 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt η (hasDerivAt_lineInt h hG hGs hη)
  simpa [Function.comp_def] using h1

theorem hasDerivAt_lineInt_re (h : HalfPlaneBd s M) (hG : ContDiff ℝ 1 G)
    (hGs : HasCompactSupport G) {η : ℝ} (hη : 0 < η) :
    HasDerivAt (fun η => (lineInt s G η).re) (lineInt s (deriv G) η).im η := by
  have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt η (hasDerivAt_lineInt h hG hGs hη)
  simpa [Function.comp_def] using h1

/-- `Ψ(η) = Im J_g(η) + η Re J_{g'}(η) = Im ∫ (g + iηg')(x) s(x + iη) dx`. -/
noncomputable def hsPsi (s : ℂ → ℂ) (g : ℝ → ℝ) (η : ℝ) : ℝ :=
  (lineInt s g η).im + η * (lineInt s (deriv g) η).re

theorem contDiff_one_deriv (hg : ContDiff ℝ 2 g) : ContDiff ℝ 1 (deriv g) := by
  have h : ContDiff ℝ (1 + 1) g := by
    rw [one_add_one_eq_two]
    exact hg
  exact (contDiff_succ_iff_deriv.1 h).2.2

/-- `Ψ'(η) = η Im J_{g''}(η)`: the terms with `g'` cancel. -/
theorem hasDerivAt_hsPsi (h : HalfPlaneBd s M) (hg : ContDiff ℝ 2 g) (hgs : HasCompactSupport g)
    {η : ℝ} (hη : 0 < η) :
    HasDerivAt (hsPsi s g) (η * (lineInt s (deriv (deriv g)) η).im) η := by
  have h1 := hasDerivAt_lineInt_im h (hg.of_le one_le_two) hgs hη
  have h2 := (hasDerivAt_id η).mul
    (hasDerivAt_lineInt_re h (contDiff_one_deriv hg) hgs.deriv hη)
  refine (h1.add h2).congr_deriv ?_
  simp only [id]
  ring

theorem intervalIntegrable_mul_lineInt_im (h : HalfPlaneBd s M) (hG : Continuous G)
    (hGs : HasCompactSupport G) {b : ℝ} (hb : 0 ≤ b) :
    IntervalIntegrable (fun η => η * (lineInt s G η).im) volume 0 b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb]
  refine Integrable.mono' (integrable_const ((∫ x, |G x|) * M)) ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    exact continuousOn_id.mul (Complex.continuous_im.comp_continuousOn
      ((continuousOn_lineInt h hG hGs).mono fun η hη => hη.1))
  · rw [ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun η hη => ?_
    have hη : 0 < η := hη.1
    have h1 : ‖lineInt s G η‖ ≤ (∫ x, |G x|) * (M / η) := by
      refine (norm_lineInt_le s G η).trans ?_
      rw [← integral_mul_const]
      exact integral_mono (h.integrable_abs hG hGs hη)
        ((hG.integrable_of_hasCompactSupport hGs).abs.mul_const _) fun x =>
          mul_le_mul_of_nonneg_left (h.bd ⟨x, η⟩ hη) (abs_nonneg _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hη]
    calc η * |(lineInt s G η).im| ≤ η * ((∫ x, |G x|) * (M / η)) :=
          mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans h1) hη.le
      _ = _ := by field_simp

theorem lineInt_im_sub (h : HalfPlaneBd s M) (hG : ContDiff ℝ 1 G)
    (hGs : HasCompactSupport G) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (lineInt s G a).im = (lineInt s G b).im + ∫ η in a..b, (lineInt s (deriv G) η).re := by
  have hc : ContinuousOn (fun η => -(lineInt s (deriv G) η).re) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact (Complex.continuous_re.comp_continuousOn ((continuousOn_lineInt h
      (hG.continuous_deriv le_rfl) hGs.deriv).mono fun η hη => ha.trans_le hη.1)).neg
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun η => (lineInt s G η).im) (fun η hη => by
      rw [uIcc_of_le hab] at hη
      exact hasDerivAt_lineInt_im h hG hGs (ha.trans_le hη.1)) hc.intervalIntegrable
  rw [intervalIntegral.integral_neg] at h1
  linarith

variable {μ₁ μ₂ : Measure ℝ} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]

theorem halfPlaneBd_diff (hs : ∀ z : ℂ, 0 < z.im → s z = stieltjes μ₁ z - stieltjes μ₂ z) :
    HalfPlaneBd s (μ₁.real univ + μ₂.real univ) :=
  (halfPlaneBd_stieltjes μ₁).sub (halfPlaneBd_stieltjes μ₂) hs

theorem lineInt_diff (hs : ∀ z : ℂ, 0 < z.im → s z = stieltjes μ₁ z - stieltjes μ₂ z)
    (hG : Continuous G) (hGs : HasCompactSupport G) {η : ℝ} (hη : 0 < η) :
    lineInt s G η = lineInt (stieltjes μ₁) G η - lineInt (stieltjes μ₂) G η := by
  rw [lineInt, lineInt, lineInt, ← integral_sub
    ((halfPlaneBd_stieltjes μ₁).integrable_line hG hGs hη)
    ((halfPlaneBd_stieltjes μ₂).integrable_line hG hGs hη)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [hs ⟨x, η⟩ hη, mul_sub]

/-- `Ψ(η) → π ∫ g dν` as `η ↓ 0`, `ν = μ₁ - μ₂`. -/
theorem tendsto_hsPsi (hs : ∀ z : ℂ, 0 < z.im → s z = stieltjes μ₁ z - stieltjes μ₂ z)
    (hg : ContDiff ℝ 2 g) (hgs : HasCompactSupport g) :
    Tendsto (hsPsi s g) (𝓝[>] 0) (𝓝 (Real.pi * (∫ x, g x ∂μ₁ - ∫ x, g x ∂μ₂))) := by
  have hc := hg.continuous
  have hc' := (contDiff_one_deriv hg).continuous
  have h1 := (tendsto_lineInt_im μ₁ hc hgs).sub (tendsto_lineInt_im μ₂ hc hgs)
  have h2 := (tendsto_mul_lineInt_re μ₁ hc' hgs.deriv).sub
    (tendsto_mul_lineInt_re μ₂ hc' hgs.deriv)
  have h3 := h1.add h2
  rw [sub_zero, add_zero, ← mul_sub] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  rw [hsPsi, lineInt_diff hs hc hgs hη, lineInt_diff hs hc' hgs.deriv hη, Complex.sub_im,
    Complex.sub_re]
  ring

/-- **The Helffer-Sjostrand formula below the height `η₀`**:
`π ∫ g dν = Ψ(η₀) - ∫₀^{η₀} η ∫ g''(x) Im s(x + iη) dx dη`. -/
theorem hs_formula (hs : ∀ z : ℂ, 0 < z.im → s z = stieltjes μ₁ z - stieltjes μ₂ z)
    (hg : ContDiff ℝ 2 g) (hgs : HasCompactSupport g) {η₀ : ℝ} (h0 : 0 < η₀) :
    Real.pi * (∫ x, g x ∂μ₁ - ∫ x, g x ∂μ₂) =
      hsPsi s g η₀ - ∫ η in (0 : ℝ)..η₀, η * (lineInt s (deriv (deriv g)) η).im := by
  have h := halfPlaneBd_diff hs
  have hc'' : Continuous (deriv (deriv g)) := (contDiff_one_deriv hg).continuous_deriv le_rfl
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto h0
    (fun η hη => hasDerivAt_hsPsi h hg hgs hη.1)
    (intervalIntegrable_mul_lineInt_im h hc'' hgs.deriv.deriv h0.le)
    (tendsto_hsPsi hs hg hgs)
    ((hasDerivAt_hsPsi h hg hgs h0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  linarith

end Formula

end AnisotropicLocalLaws
