import AnisotropicLocalLaws.Dyson.LimitingMeasure

/-! # Horizontal integrals of holomorphic functions

`HalfPlaneBd` records holomorphy and inverse-height bounds on a function and its derivative.
`lineInt` integrates that function against a real test function along a horizontal line.
`hasDerivAt_lineInt` differentiates this integral for compactly supported `C¹` tests.
`swap_strip` interchanges horizontal and vertical integration under an integrable bound.
-/

open MeasureTheory Filter Set Topology

namespace AnisotropicLocalLaws

/-- `s` is holomorphic on the upper half plane, `|s(z)| ≤ M/Im z` and `|s'(z)| ≤ M/(Im z)²`. -/
structure HalfPlaneBd (s : ℂ → ℂ) (M : ℝ) : Prop where
  diff : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ s z
  bd : ∀ z : ℂ, 0 < z.im → ‖s z‖ ≤ M / z.im
  bd' : ∀ z : ℂ, 0 < z.im → ‖deriv s z‖ ≤ M / z.im ^ 2

/-- `J_G(η) = ∫ G(x) s(x + iη) dx`. -/
noncomputable def lineInt (s : ℂ → ℂ) (G : ℝ → ℝ) (η : ℝ) : ℂ :=
  ∫ x : ℝ, (G x : ℂ) * s ⟨x, η⟩

theorem hasDerivAt_mk_re (x η : ℝ) : HasDerivAt (fun x : ℝ => (⟨x, η⟩ : ℂ)) 1 x := by
  have h := (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((η : ℂ) * Complex.I)
  simp only [Complex.mk_eq_add_mul_I]
  simpa using h

theorem hasDerivAt_mk_im (x η : ℝ) : HasDerivAt (fun η : ℝ => (⟨x, η⟩ : ℂ)) Complex.I η := by
  have h := ((Complex.ofRealCLM.hasDerivAt (x := η)).mul_const Complex.I).const_add (x : ℂ)
  simp only [Complex.mk_eq_add_mul_I]
  simpa using h

section Line
variable {s : ℂ → ℂ} {M : ℝ} {G : ℝ → ℝ}

theorem HalfPlaneBd.nonneg (h : HalfPlaneBd s M) : 0 ≤ M := by
  have := (norm_nonneg _).trans (h.bd Complex.I (by simp))
  simpa using this

theorem HalfPlaneBd.sub {s₁ s₂ : ℂ → ℂ} {M₁ M₂ : ℝ} (h₁ : HalfPlaneBd s₁ M₁)
    (h₂ : HalfPlaneBd s₂ M₂) (hs : ∀ z : ℂ, 0 < z.im → s z = s₁ z - s₂ z) :
    HalfPlaneBd s (M₁ + M₂) := by
  have key : ∀ z : ℂ, 0 < z.im → HasDerivAt s (deriv s₁ z - deriv s₂ z) z := by
    intro z hz
    have h := ((h₁.diff z hz).hasDerivAt).sub ((h₂.diff z hz).hasDerivAt)
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz] with w hw
    exact hs w hw
  refine ⟨fun z hz => (key z hz).differentiableAt, fun z hz => ?_, fun z hz => ?_⟩
  · rw [hs z hz, add_div]
    exact (norm_sub_le _ _).trans (add_le_add (h₁.bd z hz) (h₂.bd z hz))
  · rw [(key z hz).deriv, add_div]
    exact (norm_sub_le _ _).trans (add_le_add (h₁.bd' z hz) (h₂.bd' z hz))

/-- `s` is continuous on the upper half plane, in the two real coordinates. -/
theorem HalfPlaneBd.continuousOn (h : HalfPlaneBd s M) :
    ContinuousOn (fun q : ℝ × ℝ => s ⟨q.1, q.2⟩) (univ ×ˢ Ioi 0) := by
  intro q hq
  have h1 : ContinuousAt s ⟨q.1, q.2⟩ := (h.diff ⟨q.1, q.2⟩ hq.2).continuousAt
  have h2 : Continuous fun q : ℝ × ℝ => (⟨q.1, q.2⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous
  exact (ContinuousAt.comp (f := fun q : ℝ × ℝ => (⟨q.1, q.2⟩ : ℂ)) h1
    h2.continuousAt).continuousWithinAt

theorem HalfPlaneBd.continuous_line (h : HalfPlaneBd s M) {η : ℝ} (hη : 0 < η) :
    Continuous fun x : ℝ => s ⟨x, η⟩ :=
  continuous_iff_continuousAt.2 fun x =>
    ((h.diff ⟨x, η⟩ hη).hasDerivAt.scomp x (hasDerivAt_mk_re x η)).continuousAt

theorem HalfPlaneBd.integrable_line (h : HalfPlaneBd s M) (hG : Continuous G)
    (hGs : HasCompactSupport G) {η : ℝ} (hη : 0 < η) :
    Integrable fun x : ℝ => (G x : ℂ) * s ⟨x, η⟩ := by
  refine Continuous.integrable_of_hasCompactSupport
    ((Complex.continuous_ofReal.comp hG).mul (h.continuous_line hη)) ?_
  exact (hGs.comp_left (g := fun t : ℝ => (t : ℂ)) Complex.ofReal_zero).mul_right

theorem HalfPlaneBd.integrable_abs (h : HalfPlaneBd s M) (hG : Continuous G)
    (hGs : HasCompactSupport G) {η : ℝ} (hη : 0 < η) :
    Integrable fun x : ℝ => |G x| * ‖s ⟨x, η⟩‖ := by
  refine (h.integrable_line hG hGs hη).norm.congr (Eventually.of_forall fun x => ?_)
  simp

theorem lineInt_im (h : HalfPlaneBd s M) (hG : Continuous G)
    (hGs : HasCompactSupport G) {η : ℝ} (hη : 0 < η) :
    (lineInt s G η).im = ∫ x : ℝ, G x * (s ⟨x, η⟩).im := by
  have e : ∫ x : ℝ, ((G x : ℂ) * s ⟨x, η⟩).im = (∫ x : ℝ, (G x : ℂ) * s ⟨x, η⟩).im :=
    integral_im (𝕜 := ℂ) (h.integrable_line hG hGs hη)
  rw [lineInt, ← e]
  simp only [Complex.im_ofReal_mul]

theorem lineInt_re (h : HalfPlaneBd s M) (hG : Continuous G)
    (hGs : HasCompactSupport G) {η : ℝ} (hη : 0 < η) :
    (lineInt s G η).re = ∫ x : ℝ, G x * (s ⟨x, η⟩).re := by
  have e : ∫ x : ℝ, ((G x : ℂ) * s ⟨x, η⟩).re = (∫ x : ℝ, (G x : ℂ) * s ⟨x, η⟩).re :=
    integral_re (𝕜 := ℂ) (h.integrable_line hG hGs hη)
  rw [lineInt, ← e]
  simp only [Complex.re_ofReal_mul]

theorem norm_lineInt_le (s : ℂ → ℂ) (G : ℝ → ℝ) (η : ℝ) :
    ‖lineInt s G η‖ ≤ ∫ x : ℝ, |G x| * ‖s ⟨x, η⟩‖ := by
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  simp

theorem abs_im_lineInt_le (h : HalfPlaneBd s M) (hG : Continuous G)
    (hGs : HasCompactSupport G) {η : ℝ} (hη : 0 < η) :
    |(lineInt s G η).im| ≤ ∫ x : ℝ, |G x| * |(s ⟨x, η⟩).im| := by
  rw [lineInt_im h hG hGs hη]
  refine (norm_integral_le_integral_norm (G := ℝ) _).trans (le_of_eq ?_)
  simp only [Real.norm_eq_abs, abs_mul]

/-- **`J_G'(η) = -i J_{G'}(η)`**: `∂_η s = i ∂_x s`, then integration by parts in `x`. -/
theorem hasDerivAt_lineInt (h : HalfPlaneBd s M) (hG : ContDiff ℝ 1 G)
    (hGs : HasCompactSupport G) {η : ℝ} (hη : 0 < η) :
    HasDerivAt (lineInt s G) (-Complex.I * lineInt s (deriv G) η) η := by
  have hc := hG.continuous
  have hc' : Continuous (deriv G) := hG.continuous_deriv le_rfl
  have hx : ∀ x : ℝ, HasDerivAt (fun x : ℝ => s ⟨x, η⟩) (deriv s ⟨x, η⟩) x := fun x => by
    have h1 := (h.diff ⟨x, η⟩ hη).hasDerivAt.scomp x (hasDerivAt_mk_re x η)
    rwa [one_smul] at h1
  have hdc : AEStronglyMeasurable (fun x : ℝ => deriv s ⟨x, η⟩) volume := by
    have e : (fun x : ℝ => deriv s ⟨x, η⟩) = deriv fun x : ℝ => s ⟨x, η⟩ :=
      funext fun x => (hx x).deriv.symm
    rw [e]
    exact (stronglyMeasurable_deriv _).aestronglyMeasurable
  have hGi : Integrable G := hc.integrable_of_hasCompactSupport hGs
  have hη2 : 0 < η / 2 := half_pos hη
  have hpos : ∀ e ∈ Metric.ball η (η / 2), η / 2 < e := by
    intro e he
    rw [Real.ball_eq_Ioo] at he
    linarith [he.1]
  have hD := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ)
    (F := fun (e : ℝ) (x : ℝ) => (G x : ℂ) * s ⟨x, e⟩)
    (F' := fun (e : ℝ) (x : ℝ) => (G x : ℂ) * (Complex.I * deriv s ⟨x, e⟩))
    (bound := fun x => |G x| * (M / (η / 2) ^ 2)) (μ := volume)
    (Metric.ball_mem_nhds η hη2)
    (by
      filter_upwards [lt_mem_nhds hη] with e he
      exact (h.integrable_line hc hGs he).aestronglyMeasurable)
    (h.integrable_line hc hGs hη)
    ((Complex.continuous_ofReal.comp hc).aestronglyMeasurable.mul (hdc.const_mul _))
    (Eventually.of_forall fun x e he => by
      have h1 := hpos e he
      have h2 : ‖deriv s ⟨x, e⟩‖ ≤ M / (η / 2) ^ 2 :=
        (h.bd' ⟨x, e⟩ (hη2.trans h1)).trans
          (div_le_div_of_nonneg_left h.nonneg (by positivity)
            (pow_le_pow_left₀ hη2.le h1.le 2))
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
    (hGi.abs.mul_const _)
    (Eventually.of_forall fun x e he => by
      have h1 := hη2.trans (hpos e he)
      have h2 := (h.diff ⟨x, e⟩ h1).hasDerivAt.scomp e (hasDerivAt_mk_im x e)
      rw [smul_eq_mul] at h2
      exact h2.const_mul (G x : ℂ))
  have hderiv : Integrable fun x : ℝ => (G x : ℂ) * deriv s ⟨x, η⟩ := by
    refine (hD.1.const_mul (-Complex.I)).congr (Eventually.of_forall fun x => ?_)
    linear_combination (-(G x : ℂ) * deriv s ⟨x, η⟩) * Complex.I_mul_I
  have hparts := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun x : ℝ => (G x : ℂ)) (v := fun x : ℝ => s ⟨x, η⟩)
    (u' := fun x : ℝ => ((deriv G x : ℝ) : ℂ)) (v' := fun x : ℝ => deriv s ⟨x, η⟩)
    (fun x _ => ((hG.differentiable one_ne_zero) x).hasDerivAt.ofReal_comp) (fun x _ => hx x) hderiv
    (h.integrable_line hc' hGs.deriv hη) (h.integrable_line hc hGs hη)
  have e : ∫ x : ℝ, (G x : ℂ) * (Complex.I * deriv s ⟨x, η⟩) =
      -Complex.I * lineInt s (deriv G) η := by
    rw [lineInt, neg_mul, ← mul_neg, ← hparts, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  rw [← e]
  exact hD.2

theorem continuousOn_lineInt (h : HalfPlaneBd s M) (hG : Continuous G)
    (hGs : HasCompactSupport G) : ContinuousOn (lineInt s G) (Ioi 0) := by
  intro η hη
  have hη : 0 < η := hη
  have hη2 : 0 < η / 2 := half_pos hη
  refine ContinuousAt.continuousWithinAt ?_
  refine continuousAt_of_dominated (bound := fun x => |G x| * (M / (η / 2))) ?_ ?_
    ((hG.integrable_of_hasCompactSupport hGs).abs.mul_const _) ?_
  · filter_upwards [lt_mem_nhds hη] with e he
    exact (h.integrable_line hG hGs he).aestronglyMeasurable
  · filter_upwards [lt_mem_nhds (half_lt_self hη)] with e he
    refine Eventually.of_forall fun x => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((h.bd ⟨x, e⟩ (hη2.trans he)).trans
      (div_le_div_of_nonneg_left h.nonneg hη2 he.le)) (abs_nonneg _)
  · refine Eventually.of_forall fun x => ?_
    exact (((h.diff ⟨x, η⟩ hη).hasDerivAt.scomp η
      (hasDerivAt_mk_im x η)).continuousAt).const_mul _

end Line

/-! ### Fubini on a strip -/

/-- A function continuous on the open upper half plane and dominated by an integrable function of
`x` is integrable on `ℝ × (a, b]`, `0 ≤ a`. -/
theorem integrable_strip {φ : ℝ × ℝ → ℝ} {D : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a)
    (hφ : ContinuousOn φ (univ ×ˢ Ioi 0)) (hD : Integrable D)
    (hb : ∀ x, ∀ η ∈ Ioc a b, |φ (x, η)| ≤ D x) :
    Integrable φ ((volume : Measure ℝ).prod (volume.restrict (Ioc a b))) := by
  have e : (volume : Measure ℝ).prod (volume.restrict (Ioc a b)) =
      ((volume : Measure ℝ).prod volume).restrict (univ ×ˢ Ioc a b) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hm : MeasurableSet ((univ : Set ℝ) ×ˢ Ioc a b) := MeasurableSet.univ.prod measurableSet_Ioc
  refine Integrable.mono' (g := fun q => D q.1 * (1 : ℝ))
    (hD.mul_prod (integrable_const (1 : ℝ))) ?_ ?_
  · rw [e]
    exact (hφ.mono (prod_mono subset_rfl fun η hη => ha.trans_lt hη.1)).aestronglyMeasurable hm
  · rw [e, ae_restrict_iff' hm]
    exact Eventually.of_forall fun q hq => by simpa using hb q.1 q.2 hq.2

/-- **Fubini on a strip**, with the inner integral over `η` written as an interval integral. -/
theorem swap_strip {φ : ℝ × ℝ → ℝ} {D : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hφ : ContinuousOn φ (univ ×ˢ Ioi 0)) (hD : Integrable D)
    (hb : ∀ x, ∀ η ∈ Ioc a b, |φ (x, η)| ≤ D x) :
    (∫ x : ℝ, ∫ η in a..b, φ (x, η)) = ∫ η in a..b, ∫ x : ℝ, φ (x, η) := by
  simp only [intervalIntegral.integral_of_le hab]
  exact integral_integral_swap (f := fun x η => φ (x, η)) (integrable_strip ha hφ hD hb)

end AnisotropicLocalLaws
