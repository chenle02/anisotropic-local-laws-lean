import AnisotropicLocalLaws.Stieltjes.HerglotzRepresentation

/-! # Poisson bounds from boundary values

`poisson_semigroup` computes the convolution of Poisson kernels for `0 < b < a`.
`poisson_shift_le` bounds a Poisson average of a nonnegative imaginary part at height `b`.
`poisson_boundary_le` transfers a nonnegative boundary lower bound to the upper half-plane.
`integral_poisson_window` evaluates the kernel mass of a symmetric interval.
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace AnisotropicLocalLaws

open AnisotropicLocalLaws.CauchyTransform (poissonKernel_nonneg continuous_poissonKernel poissonKernel_le)

/-- Continuous real and imaginary coordinates define a continuous complex-valued map. -/
local notation "pK" => CauchyTransform.poissonKernel

theorem continuous_mk {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => (⟨f x, g x⟩ : ℂ) :=
  Complex.equivRealProdCLM.symm.continuous.comp (hf.prodMk hg)

theorem integrable_poissonK {a : ℝ} (ha : 0 < a) : Integrable (pK a) := by
  have h := AnisotropicLocalLaws.CauchyTransform.integrable_poissonKernel 0 ⟨a, ha.le⟩
  simp only [sub_zero] at h
  exact h

theorem integral_poissonK {a : ℝ} (ha : 0 < a) : ∫ t, pK a t = 1 := by
  have h := AnisotropicLocalLaws.CauchyTransform.integral_poissonKernel_eq_one 0 (γ := ⟨a, ha.le⟩)
    (fun h => ha.ne' (congrArg NNReal.toReal h))
  simp only [sub_zero] at h
  exact h

theorem poissonK_neg (a t : ℝ) : pK a (-t) = pK a t := by
  simp [CauchyTransform.poissonKernel]

theorem hasDerivAt_arctan_scaled {a : ℝ} (ha : 0 < a) (s t : ℝ) :
    HasDerivAt (fun t => a⁻¹ * Real.arctan ((t - s) / a)) (1 / ((t - s) ^ 2 + a ^ 2)) t := by
  have h1 : HasDerivAt (fun t : ℝ => (t - s) / a) (1 / a) t :=
    ((hasDerivAt_id t).sub_const s).div_const a
  have h2 := (h1.arctan).const_mul a⁻¹
  convert h2 using 1
  field_simp
  ring

theorem tendsto_log_ratio (a b s : ℝ) (ha : 0 < a) (hb : 0 < b) {l : Filter ℝ}
    (hl : Tendsto (fun t : ℝ => t⁻¹) l (𝓝 0)) (hne : ∀ᶠ t in l, t ≠ 0) :
    Tendsto (fun t : ℝ => Real.log (t ^ 2 + a ^ 2) - Real.log ((t - s) ^ 2 + b ^ 2)) l (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => (1 + a ^ 2 * (t⁻¹) ^ 2) /
      ((1 - s * t⁻¹) ^ 2 + b ^ 2 * (t⁻¹) ^ 2)) l
      (𝓝 ((1 + a ^ 2 * 0 ^ 2) / ((1 - s * 0) ^ 2 + b ^ 2 * 0 ^ 2))) :=
    (((hl.pow 2).const_mul _).const_add _).div
      ((((hl.const_mul s).const_sub 1).pow 2).add ((hl.pow 2).const_mul _)) (by norm_num)
  have h2 := h1.log (by norm_num)
  have e : Real.log ((1 + a ^ 2 * 0 ^ 2) / ((1 - s * 0) ^ 2 + b ^ 2 * 0 ^ 2)) = 0 := by norm_num
  rw [e] at h2
  refine h2.congr' ?_
  filter_upwards [hne] with t ht
  have hp : 0 < t ^ 2 + a ^ 2 := by positivity
  have hq : 0 < (t - s) ^ 2 + b ^ 2 := by positivity
  rw [← Real.log_div hp.ne' hq.ne']
  congr 1
  have e1 : 1 + a ^ 2 * (t⁻¹) ^ 2 = (t ^ 2 + a ^ 2) / t ^ 2 := by field_simp
  have e2 : (1 - s * t⁻¹) ^ 2 + b ^ 2 * (t⁻¹) ^ 2 = ((t - s) ^ 2 + b ^ 2) / t ^ 2 := by
    field_simp
  rw [e1, e2, div_div_div_cancel_right₀ (by positivity)]

theorem integrable_poissonK_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : ℝ) :
    Integrable (fun t => pK a t * pK b (t - s)) := by
  refine (integrable_poissonK ha).mul_bdd (c := (Real.pi * b)⁻¹) ?_
    (Eventually.of_forall fun t => ?_)
  · exact ((continuous_poissonKernel hb).comp (by fun_prop)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (poissonKernel_nonneg hb.le _)]
    exact poissonKernel_le hb _

/-- For `0 < b < a`, convolution of the Poisson kernels
at heights `a` and `b` gives the kernel at height `a + b`. -/
theorem poisson_semigroup {a b : ℝ} (hb : 0 < b) (hab : b < a) (s : ℝ) :
    ∫ t, pK a t * pK b (t - s) = pK (a + b) s := by
  have ha : 0 < a := hb.trans hab
  have hπ := Real.pi_pos
  have hd : 0 < (a - b) ^ 2 := pow_pos (sub_pos.mpr hab) 2
  set N := (s ^ 2 + (a + b) ^ 2) * (s ^ 2 + (a - b) ^ 2) with hN
  have hN0 : 0 < N := by positivity
  set K := s ^ 2 + b ^ 2 - a ^ 2 with hK
  set L := s ^ 2 + a ^ 2 - b ^ 2 with hL
  let c := a * b / (Real.pi ^ 2 * N)
  let G : ℝ → ℝ := fun t => c * (s * (Real.log (t ^ 2 + a ^ 2) - Real.log ((t - s) ^ 2 + b ^ 2)) +
    (K * (a⁻¹ * Real.arctan ((t - 0) / a)) + L * (b⁻¹ * Real.arctan ((t - s) / b))))
  have hG : ∀ t, HasDerivAt G (pK a t * pK b (t - s)) t := by
    intro t
    have hp : 0 < t ^ 2 + a ^ 2 := by positivity
    have hq : 0 < (t - s) ^ 2 + b ^ 2 := by positivity
    have d1 : HasDerivAt (fun t : ℝ => Real.log (t ^ 2 + a ^ 2)) (2 * t / (t ^ 2 + a ^ 2)) t := by
      have := ((hasDerivAt_pow 2 t).add_const (a ^ 2)).log hp.ne'
      simpa using this
    have d2 : HasDerivAt (fun t : ℝ => Real.log ((t - s) ^ 2 + b ^ 2))
        (2 * (t - s) / ((t - s) ^ 2 + b ^ 2)) t := by
      have := ((((hasDerivAt_id t).sub_const s).pow 2).add_const (b ^ 2)).log hq.ne'
      simpa using this
    have h := (((d1.sub d2).const_mul s).add (((hasDerivAt_arctan_scaled ha 0 t).const_mul K).add
      ((hasDerivAt_arctan_scaled hb s t).const_mul L))).const_mul c
    convert h using 1
    have hp' : t ^ 2 + a ^ 2 ≠ 0 := hp.ne'
    have hq' : (t - s) ^ 2 + b ^ 2 ≠ 0 := hq.ne'
    have hN' : N ≠ 0 := hN0.ne'
    simp only [CauchyTransform.poissonKernel, c, sub_zero]
    have key : s * (2 * t * ((t - s) ^ 2 + b ^ 2) - 2 * (t - s) * (t ^ 2 + a ^ 2)) +
        (K * ((t - s) ^ 2 + b ^ 2) + L * (t ^ 2 + a ^ 2)) = N := by
      rw [hN, hK, hL]; ring
    have e : s * (2 * t / (t ^ 2 + a ^ 2) - 2 * (t - s) / ((t - s) ^ 2 + b ^ 2)) +
        (K * (1 / (t ^ 2 + a ^ 2)) + L * (1 / ((t - s) ^ 2 + b ^ 2))) =
        N / ((t ^ 2 + a ^ 2) * ((t - s) ^ 2 + b ^ 2)) := by
      rw [← key]; field_simp
    rw [e]
    field_simp
  have htop : Tendsto G atTop (𝓝 (c * (s * 0 + (K * (a⁻¹ * (Real.pi / 2)) +
      L * (b⁻¹ * (Real.pi / 2)))))) := by
    have t1 : ∀ (r x : ℝ), 0 < r → Tendsto (fun t : ℝ => (t - x) / r) atTop atTop := fun r x hr =>
      (tendsto_atTop_add_const_right _ (-x) tendsto_id).atTop_div_const hr
    have t2 := Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
    exact (((tendsto_log_ratio a b s ha hb tendsto_inv_atTop_zero
      (eventually_ne_atTop 0)).const_mul s).add
        ((((t2.comp (t1 a 0 ha)).const_mul _).const_mul K).add
        (((t2.comp (t1 b s hb)).const_mul _).const_mul L))).const_mul c
  have hbot : Tendsto G atBot (𝓝 (c * (s * 0 + (K * (a⁻¹ * (-(Real.pi / 2))) +
      L * (b⁻¹ * (-(Real.pi / 2))))))) := by
    have t1 : ∀ (r x : ℝ), 0 < r → Tendsto (fun t : ℝ => (t - x) / r) atBot atBot := fun r x hr =>
      (tendsto_atBot_add_const_right _ (-x) tendsto_id).atBot_div_const hr
    have t2 := Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds
    exact (((tendsto_log_ratio a b s ha hb tendsto_inv_atBot_zero
      (eventually_ne_atBot 0)).const_mul s).add
        ((((t2.comp (t1 a 0 ha)).const_mul _).const_mul K).add
        (((t2.comp (t1 b s hb)).const_mul _).const_mul L))).const_mul c
  rw [integral_of_hasDerivAt_of_tendsto hG (integrable_poissonK_mul ha hb s) hbot htop]
  have key : K * b + L * a = (a + b) * (s ^ 2 + (a - b) ^ 2) := by rw [hK, hL]; ring
  have hs : s ^ 2 + (a - b) ^ 2 ≠ 0 := by positivity
  have hs' : s ^ 2 + (a + b) ^ 2 ≠ 0 := by positivity
  calc _ = (K * b + L * a) / (Real.pi * N) := by
        have hN' : N ≠ 0 := hN0.ne'
        simp only [c]; field_simp; ring
    _ = _ := by rw [key, hN, CauchyTransform.poissonKernel]; field_simp

/-- The Poisson semigroup identity as an identity of integrals in `[0, ∞]`. -/
theorem lintegral_poisson_mul {a b : ℝ} (hb : 0 < b) (hab : b < a) (E T : ℝ) :
    ∫⁻ t, ENNReal.ofReal (pK a (t - E)) * ENNReal.ofReal (pK b (T - t)) =
      ENNReal.ofReal (pK (a + b) (T - E)) := by
  have ha : 0 < a := hb.trans hab
  have e : ∀ t, pK a (t - E) * pK b (T - t) =
      (fun t => pK a t * pK b (t - (T - E))) (t - E) := by
    intro t
    rw [← poissonK_neg b (T - t)]
    congr 2; ring
  have hi : Integrable (fun t => pK a (t - E) * pK b (T - t)) := by
    simp_rw [e]
    exact (integrable_poissonK_mul ha hb (T - E)).comp_sub_right E
  rw [← poisson_semigroup hb hab (T - E),
    ← integral_sub_right_eq_self (fun t => pK a t * pK b (t - (T - E))) E,
    ← integral_congr_ae (Eventually.of_forall e), ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun t => mul_nonneg (poissonKernel_nonneg ha.le _)
        (poissonKernel_nonneg hb.le _))]
  exact lintegral_congr fun t => (ENNReal.ofReal_mul (poissonKernel_nonneg ha.le _)).symm

open AnisotropicLocalLaws.HerglotzRepresentation in
/-- The Herglotz representation `im_rep` of the library with values in `[0, ∞]`. -/
theorem ofReal_im_rep {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F GlobalSolution.upper)
    (him : ∀ z ∈ GlobalSolution.upper, 0 ≤ (F z).im) :
    ∃ (σ : Measure ℝ) (_ : IsFiniteMeasure σ) (m : ℝ), 0 ≤ m ∧ ∀ z ∈ GlobalSolution.upper,
      ENNReal.ofReal (F z).im = ENNReal.ofReal (z.im * m) +
        ∫⁻ θ, ENNReal.ofReal (Real.pi * (1 + tmap θ ^ 2)) *
          ENNReal.ofReal (pK z.im (tmap θ - z.re)) ∂σ := by
  obtain ⟨σ, hσ⟩ := im_rep hF him
  refine ⟨(σ : Measure ℝ).restrict infSetᶜ, inferInstance, (σ : Measure ℝ).real infSet,
    measureReal_nonneg, fun z hz => ?_⟩
  have hz' : 0 < z.im := hz
  have h0 : ∀ θ, 0 ≤ (1 + tmap θ ^ 2) * z.im / ((tmap θ - z.re) ^ 2 + z.im ^ 2) :=
    fun θ => by positivity
  have hint : Integrable (fun θ => (1 + tmap θ ^ 2) * z.im / ((tmap θ - z.re) ^ 2 + z.im ^ 2))
      ((σ : Measure ℝ).restrict infSetᶜ) := by
    have h1 : Integrable (poissonBCF (invcay_mem_ball hz)) ((σ : Measure ℝ).restrict infSetᶜ) :=
      (poissonBCF (invcay_mem_ball hz)).integrable _
    refine h1.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_infSet.compl] with θ hθ
    rw [poissonBCF_apply, poisson_split hz θ, ite_eq_right hθ]
  rw [hσ z hz, ENNReal.ofReal_add (by positivity) (integral_nonneg h0),
    ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall h0)]
  congr 1
  refine lintegral_congr fun θ => ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have : (tmap θ - z.re) ^ 2 + z.im ^ 2 ≠ 0 := by positivity
  simp only [CauchyTransform.poissonKernel]
  field_simp

/-- For a holomorphic `F` with nonnegative imaginary part and `0 < b < a`,
the extended nonnegative Poisson integral of `Im F` at height `b` is at most
`Im F(E + i(a + b))`. -/
theorem poisson_shift_le {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F GlobalSolution.upper)
    (him : ∀ z ∈ GlobalSolution.upper, 0 ≤ (F z).im) {a b : ℝ} (hb : 0 < b) (hab : b < a) (E : ℝ) :
    ∫⁻ t, ENNReal.ofReal (pK a (t - E)) * ENNReal.ofReal (F ⟨t, b⟩).im ≤
      ENNReal.ofReal (F ⟨E, a + b⟩).im := by
  have ha : 0 < a := hb.trans hab
  obtain ⟨σ, hσf, m, hm, hσ⟩ := ofReal_im_rep hF him
  have hT := AnisotropicLocalLaws.HerglotzRepresentation.measurable_tmap
  have hPa := (continuous_poissonKernel ha).measurable
  have hPb := (continuous_poissonKernel hb).measurable
  rw [hσ ⟨E, a + b⟩ (show 0 < a + b by positivity)]
  simp_rw [fun t : ℝ => hσ ⟨t, b⟩ hb]
  rw [lintegral_congr fun t => mul_add _ _ _]
  have hm1 : Measurable fun t => ENNReal.ofReal (pK a (t - E)) := by fun_prop
  rw [lintegral_add_left (hm1.mul_const _)]
  refine add_le_add ?_ (le_of_eq ?_)
  · rw [lintegral_mul_const _ hm1, ← ofReal_integral_eq_lintegral_ofReal
      ((integrable_poissonK ha).comp_sub_right E)
      (Eventually.of_forall fun t => poissonKernel_nonneg ha.le _),
      integral_sub_right_eq_self (pK a) E, integral_poissonK ha, ENNReal.ofReal_one,
      one_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by simp [ha.le]) hm)
  · have hj : Measurable (Function.uncurry fun (t θ : ℝ) =>
        ENNReal.ofReal (pK a (t - E)) *
        (ENNReal.ofReal (Real.pi * (1 + AnisotropicLocalLaws.HerglotzRepresentation.tmap θ ^ 2)) *
          ENNReal.ofReal (pK b (AnisotropicLocalLaws.HerglotzRepresentation.tmap θ - t)))) := by
      unfold Function.uncurry
      fun_prop
    calc _ = ∫⁻ t, ∫⁻ θ, ENNReal.ofReal (pK a (t - E)) *
        (ENNReal.ofReal (Real.pi * (1 + AnisotropicLocalLaws.HerglotzRepresentation.tmap θ ^ 2)) *
          ENNReal.ofReal (pK b (AnisotropicLocalLaws.HerglotzRepresentation.tmap θ - t))) ∂σ := by
          refine lintegral_congr fun t => ?_
          rw [lintegral_const_mul _ (by fun_prop)]
      _ = _ := by
          rw [lintegral_lintegral_swap hj.aemeasurable]
          refine lintegral_congr fun θ => ?_
          rw [← lintegral_poisson_mul hb hab E, ← lintegral_const_mul _ (by fun_prop)]
          exact lintegral_congr fun t => by ring

/-- **The Poisson lower bound from boundary values.** Let `F` be holomorphic with `Im F ≥ 0` on
the upper half plane. If on a measurable set `J` the limit of `Im F(t + ib)`, `b ↓ 0`, exists and
is at least `c`, then `c ∫_J P_a(t - E) dt ≤ Im F(E + ia)` for all `a > 0` and real `E`. -/
theorem poisson_boundary_le {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F GlobalSolution.upper)
    (him : ∀ z ∈ GlobalSolution.upper, 0 ≤ (F z).im) {J : Set ℝ} (hJ : MeasurableSet J) {c : ℝ}
    (hc : 0 ≤ c) (hbd : ∀ t ∈ J, ∃ v, Tendsto (fun b : ℝ => (F ⟨t, b⟩).im) (𝓝[>] 0) (𝓝 v) ∧ c ≤ v)
    {a : ℝ} (ha : 0 < a) (E : ℝ) :
    c * ∫ t in J, pK a (t - E) ≤ (F ⟨E, a⟩).im := by
  have hPa := (continuous_poissonKernel ha).measurable
  have hcF : ContinuousOn F GlobalSolution.upper := hF.continuousOn
  obtain ⟨b, -, hb, hb0⟩ := exists_seq_strictAnti_tendsto' ha
  have hbw : Tendsto b atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hb0, Eventually.of_forall fun n => (hb n).1⟩
  have hmeas : ∀ n, Measurable fun t : ℝ =>
      ENNReal.ofReal (pK a (t - E)) * ENNReal.ofReal (F ⟨t, b n⟩).im := by
    intro n
    have h1 : Continuous fun t : ℝ => F ⟨t, b n⟩ :=
      hcF.comp_continuous (continuous_mk continuous_id continuous_const)
        fun t => (hb n).1
    have h2 : Measurable fun t : ℝ => (F ⟨t, b n⟩).im :=
      (Complex.continuous_im.comp h1).measurable
    fun_prop
  have hlim : Tendsto (fun n => ENNReal.ofReal (F ⟨E, a + b n⟩).im) atTop
      (𝓝 (ENNReal.ofReal (F ⟨E, a⟩).im)) := by
    have h1 : ContinuousAt F ⟨E, a⟩ :=
      hcF.continuousAt (GlobalSolution.isOpen_upper.mem_nhds (show 0 < a from ha))
    have h2 : Tendsto (fun n => (⟨E, a + b n⟩ : ℂ)) atTop (𝓝 ⟨E, a⟩) := by
      have h3 : Continuous fun x : ℝ => (⟨E, a + x⟩ : ℂ) :=
        continuous_mk continuous_const (by fun_prop)
      have := (h3.tendsto 0).comp hb0
      simpa [Function.comp_def] using this
    exact ENNReal.tendsto_ofReal ((Complex.continuous_im.tendsto _).comp (h1.tendsto.comp h2))
  have hI : IntegrableOn (fun t => pK a (t - E)) J :=
    ((integrable_poissonK ha).comp_sub_right E).integrableOn
  have main : ENNReal.ofReal (∫ t in J, pK a (t - E) * c) ≤
      ENNReal.ofReal (F ⟨E, a⟩).im := by
    rw [ofReal_integral_eq_lintegral_ofReal (hI.mul_const c)
      (Eventually.of_forall fun t => mul_nonneg (poissonKernel_nonneg ha.le _) hc)]
    calc _ ≤ ∫⁻ t in J, liminf (fun n => ENNReal.ofReal (pK a (t - E)) *
          ENNReal.ofReal (F ⟨t, b n⟩).im) atTop := by
          refine setLIntegral_mono' hJ fun t ht => ?_
          obtain ⟨v, hv, hcv⟩ := hbd t ht
          have h1 : Tendsto (fun n => ENNReal.ofReal (pK a (t - E)) *
              ENNReal.ofReal (F ⟨t, b n⟩).im) atTop
              (𝓝 (ENNReal.ofReal (pK a (t - E)) * ENNReal.ofReal v)) :=
            ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal (hv.comp hbw))
              (Or.inr ENNReal.ofReal_ne_top)
          rw [h1.liminf_eq, ENNReal.ofReal_mul (poissonKernel_nonneg ha.le _)]
          exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hcv) _
      _ ≤ liminf (fun n => ∫⁻ t in J, ENNReal.ofReal (pK a (t - E)) *
          ENNReal.ofReal (F ⟨t, b n⟩).im) atTop := lintegral_liminf_le hmeas
      _ ≤ liminf (fun n => ENNReal.ofReal (F ⟨E, a + b n⟩).im) atTop :=
          liminf_le_liminf (Eventually.of_forall fun n =>
            (setLIntegral_le_lintegral _ _).trans (poisson_shift_le hF him (hb n).1 (hb n).2 E))
      _ = _ := hlim.liminf_eq
  rw [integral_mul_const, mul_comm] at main
  exact (ENNReal.ofReal_le_ofReal_iff (him _ (show 0 < a from ha))).mp main

/-- `∫_{E-r}^{E+r} P_a(t - E) dt = (2/π) arctan(r/a)`. -/
theorem integral_poisson_window {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (E : ℝ) :
    ∫ t in Icc (E - r) (E + r), pK a (t - E) =
      2 / Real.pi * Real.arctan (r / a) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have h : ∀ t ∈ uIcc (E - r) (E + r), HasDerivAt
      (fun t => a / Real.pi * (a⁻¹ * Real.arctan ((t - E) / a))) (pK a (t - E)) t := by
    intro t _
    have h1 := (hasDerivAt_arctan_scaled ha E t).const_mul (a / Real.pi)
    convert h1 using 1
    simp only [CauchyTransform.poissonKernel]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (((continuous_poissonKernel ha).comp (by fun_prop)).intervalIntegrable _ _)]
  have e1 : (E + r - E) / a = r / a := by ring
  have e2 : (E - r - E) / a = -(r / a) := by ring
  rw [e1, e2, Real.arctan_neg]
  field_simp
  ring

end AnisotropicLocalLaws
