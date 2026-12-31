import Mathlib.MeasureTheory.Integral.PeakFunction
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Probability.Distributions.Cauchy
import Mathlib.Probability.Moments.Variance
import AnisotropicLocalLaws.Stieltjes.StieltjesTransform

/-! # Cauchy transforms and Poisson inversion

`cauchy` is the negative of the Stieltjes transform, using the Cauchy sign convention.
`neg_im_cauchy_eq_poisson_integral` identifies its imaginary part with a Poisson integral.
`tendsto_integral_poissonConvolution_measure` gives convergence against finite measures.
`measure_eq_of_cauchy_eq` proves uniqueness of a finite measure from its transform.
-/

open MeasureTheory Complex

namespace AnisotropicLocalLaws.CauchyTransform

variable {μ : Measure ℝ} {z : ℂ}

/-- The **Cauchy transform** `G_μ(z) = ∫ (z - x)⁻¹ dμ`, the free-probability
sign convention.  It is the negation of this project's Herglotz `stieltjes`. -/
noncomputable def cauchy (μ : Measure ℝ) (z : ℂ) : ℂ :=
  -AnisotropicLocalLaws.StieltjesTransform.stieltjes μ z

theorem cauchy_eq_neg_stieltjes (μ : Measure ℝ) (z : ℂ) :
    cauchy μ z = -AnisotropicLocalLaws.StieltjesTransform.stieltjes μ z := rfl





/-! ### The Poisson kernel -/

/-- The Poisson kernel for the upper half-plane, `P_η(u) = η / (π(u² + η²))`. -/
noncomputable def poissonKernel (η u : ℝ) : ℝ := η / (Real.pi * (u ^ 2 + η ^ 2))

theorem poissonKernel_nonneg {η : ℝ} (hη : 0 ≤ η) (u : ℝ) : 0 ≤ poissonKernel η u := by
  unfold poissonKernel
  rcases eq_or_lt_of_le hη with rfl | h
  · simp
  · positivity

/-- `normSq (x - (x₀ + iη)) = (x - x₀)² + η²`, the Poisson denominator. -/
theorem normSq_sub_mk (x x₀ η : ℝ) :
    Complex.normSq ((x : ℂ) - ⟨x₀, η⟩) = (x - x₀) ^ 2 + η ^ 2 := by
  simp [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

/-- For a finite measure and positive height, `-π⁻¹ Im G(x₀ + iη)`
equals its integral against the Poisson kernel centered at `x₀`. -/
theorem neg_im_cauchy_eq_poisson_integral (μ : Measure ℝ) [IsFiniteMeasure μ]
    {x₀ η : ℝ} (hη : 0 < η) :
    -(Real.pi)⁻¹ * (cauchy μ ⟨x₀, η⟩).im
      = ∫ x : ℝ, poissonKernel η (x - x₀) ∂μ := by
  have hz : (0 : ℝ) < (⟨x₀, η⟩ : ℂ).im := hη
  rw [cauchy_eq_neg_stieltjes, Complex.neg_im,
    AnisotropicLocalLaws.StieltjesTransform.im_stieltjes μ hz]
  rw [neg_mul_neg, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [normSq_sub_mk, poissonKernel]
  show (Real.pi)⁻¹ * (η / ((x - x₀) ^ 2 + η ^ 2))
      = η / (Real.pi * ((x - x₀) ^ 2 + η ^ 2))
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

/-! ### Poisson and Cauchy densities -/

theorem poissonKernel_eq_cauchyPDFReal (x₀ : ℝ) (γ : NNReal) (x : ℝ) :
    poissonKernel (γ : ℝ) (x - x₀) = ProbabilityTheory.cauchyPDFReal x₀ γ x := by
  unfold poissonKernel ProbabilityTheory.cauchyPDFReal
  rw [div_eq_mul_inv, mul_inv]
  ring

/-- The Poisson kernel at positive height has integral one. -/
theorem integral_poissonKernel_eq_one (x₀ : ℝ) {γ : NNReal} (hγ : γ ≠ 0) :
    ∫ x : ℝ, poissonKernel (γ : ℝ) (x - x₀) = 1 := by
  simp only [poissonKernel_eq_cauchyPDFReal]
  exact ProbabilityTheory.integral_cauchyPDFReal_eq_one x₀ hγ

/-- The Poisson kernel at nonnegative height is integrable. -/
theorem integrable_poissonKernel (x₀ : ℝ) (γ : NNReal) :
    Integrable (fun x : ℝ => poissonKernel (γ : ℝ) (x - x₀)) := by
  simp only [poissonKernel_eq_cauchyPDFReal]
  exact ProbabilityTheory.integrable_cauchyPDFReal x₀

/-- At positive height, `P_η(x) = η⁻¹ P_1(η⁻¹ x)`. -/
theorem poissonKernel_scaling {η : ℝ} (hη : 0 < η) (x : ℝ) :
    poissonKernel η x = η⁻¹ * poissonKernel 1 (η⁻¹ * x) := by
  unfold poissonKernel
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have hηne : η ≠ 0 := ne_of_gt hη
  have hden : x ^ 2 + η ^ 2 ≠ 0 := by positivity
  field_simp

/-- For `x ≠ 0`, `|x| P_1(x) ≤ (π |x|)⁻¹`. -/
theorem norm_mul_poissonKernel_one_le {x : ℝ} (hx : x ≠ 0) :
    |x| * poissonKernel 1 x ≤ (Real.pi * |x|)⁻¹ := by
  have hax : 0 < |x| := abs_pos.mpr hx
  have hπ : 0 < Real.pi := Real.pi_pos
  have habs : |x| * |x| = x ^ 2 := by
    rw [← abs_mul, ← sq, abs_of_nonneg (sq_nonneg x)]
  have hlhs : |x| * poissonKernel 1 x = |x| / (Real.pi * (x ^ 2 + 1 ^ 2)) := by
    unfold poissonKernel; ring
  rw [hlhs, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [habs, hπ.le, sq_nonneg x, hax.le]

/-! ### Poisson kernel decay -/

theorem poissonKernel_one_nonneg (x : ℝ) : 0 ≤ poissonKernel 1 x :=
  poissonKernel_nonneg zero_le_one x

theorem integral_poissonKernel_one_eq_one :
    ∫ x : ℝ, poissonKernel 1 x = 1 := by
  have := integral_poissonKernel_eq_one 0 (γ := 1) one_ne_zero
  simpa using this

/-- The product `‖x‖ P_1(x)` tends to zero as `x` leaves every bounded set. -/
theorem tendsto_norm_mul_poissonKernel_one :
    Filter.Tendsto (fun x : ℝ => ‖x‖ ^ 1 * poissonKernel 1 x)
      (Bornology.cobounded ℝ) (nhds 0) := by
  have hπ : 0 < Real.pi := Real.pi_pos
  refine squeeze_zero_norm' (a := fun x : ℝ => (Real.pi * |x|)⁻¹) ?_ ?_
  · -- eventually `|‖x‖ · P_1 x| ≤ (π|x|)⁻¹`
    filter_upwards [Bornology.eventually_ne_cobounded (0 : ℝ)] with x hx
    have h := norm_mul_poissonKernel_one_le hx
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (by positivity) (poissonKernel_one_nonneg x))]
    simpa using h
  · -- and `(π|x|)⁻¹ → 0`
    have habs : Filter.Tendsto (fun x : ℝ => |x|)
        (Bornology.cobounded ℝ) Filter.atTop := by
      exact Filter.Tendsto.congr (fun x => Real.norm_eq_abs x)
        (tendsto_norm_cobounded_atTop (E := ℝ))
    exact (Filter.Tendsto.const_mul_atTop hπ habs).inv_tendsto_atTop

/-! ### Convergence of Poisson integrals -/

/-- The product `‖x‖^(finrank ℝ ℝ) P_1(x)` tends to zero
as `x` leaves every bounded set. -/
theorem tendsto_finrank_norm_mul_poissonKernel_one :
    Filter.Tendsto (fun x : ℝ => ‖x‖ ^ (Module.finrank ℝ ℝ) * poissonKernel 1 x)
      (Bornology.cobounded ℝ) (nhds 0) := by
  simpa using tendsto_norm_mul_poissonKernel_one

/-- For an integrable real function continuous at zero, integration against
the scaled kernels `c P_1(c x)` tends to its value at zero as `c → ∞`. -/
theorem tendsto_integral_peak_poissonKernel {g : ℝ → ℝ}
    (hg : MeasureTheory.Integrable g) (hg0 : ContinuousAt g 0) :
    Filter.Tendsto
      (fun c : ℝ => ∫ x : ℝ, (c ^ (Module.finrank ℝ ℝ) * poissonKernel 1 (c • x)) • g x)
      Filter.atTop (nhds (g 0)) :=
  tendsto_integral_comp_smul_smul_of_integrable
    (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ))
    poissonKernel_one_nonneg integral_poissonKernel_one_eq_one
    tendsto_finrank_norm_mul_poissonKernel_one hg hg0

/-- For an integrable real function continuous at `x`, its convolution
with `c P_1(c ·)` at `x` tends to its value there as `c → ∞`. -/
theorem tendsto_poisson_convolution {f : ℝ → ℝ}
    (hf : MeasureTheory.Integrable f) {x : ℝ} (hfx : ContinuousAt f x) :
    Filter.Tendsto
      (fun c : ℝ => ∫ v : ℝ, (c ^ (Module.finrank ℝ ℝ) * poissonKernel 1 (c • v)) • f (x - v))
      Filter.atTop (nhds (f x)) := by
  have hg : MeasureTheory.Integrable (fun v : ℝ => f (x - v)) :=
    MeasureTheory.Integrable.comp_sub_left hf x
  have hsub : ContinuousAt (fun v : ℝ => x - v) 0 :=
    (continuous_const.sub continuous_id).continuousAt
  have hg0 : ContinuousAt (fun v : ℝ => f (x - v)) 0 := by
    have hf' : ContinuousAt f (x - 0) := by simpa using hfx
    exact hf'.comp hsub
  simpa using tendsto_integral_peak_poissonKernel hg hg0

/-! ### Poisson convergence against finite measures -/

/-- `P₁` is continuous: its denominator `π(u² + 1)` never vanishes. -/
theorem continuous_poissonKernel_one : Continuous (poissonKernel 1) := by
  have h : poissonKernel 1 = fun u : ℝ => 1 / (Real.pi * (u ^ 2 + 1 ^ 2)) := by
    funext u; unfold poissonKernel; ring
  rw [h]
  exact continuous_const.div (by fun_prop) fun u => by positivity

/-- For continuous `f`, its convolution with a scaled Poisson kernel
is strongly measurable as a function of the evaluation point. -/
theorem stronglyMeasurable_poissonConvolution {f : ℝ → ℝ} (hf : Continuous f)
    (c : ℝ) :
    StronglyMeasurable
      (fun x : ℝ =>
        ∫ v : ℝ, (c ^ (Module.finrank ℝ ℝ) * poissonKernel 1 (c • v)) • f (x - v)) := by
  have hkern : Continuous
      (fun p : ℝ × ℝ => c ^ (Module.finrank ℝ ℝ) * poissonKernel 1 (c • p.2)) :=
    continuous_const.mul
      (continuous_poissonKernel_one.comp (continuous_snd.const_smul c))
  have hshift : Continuous (fun p : ℝ × ℝ => f (p.1 - p.2)) :=
    hf.comp (continuous_fst.sub continuous_snd)
  have hjoint : Continuous
      (fun p : ℝ × ℝ =>
        (c ^ (Module.finrank ℝ ℝ) * poissonKernel 1 (c • p.2)) • f (p.1 - p.2)) :=
    hkern.smul hshift
  exact StronglyMeasurable.integral_prod_right'
    (f := fun p : ℝ × ℝ =>
      (c ^ (Module.finrank ℝ ℝ) * poissonKernel 1 (c • p.2)) • f (p.1 - p.2))
    hjoint.stronglyMeasurable

/-- A uniform absolute bound on `f` also bounds its convolution
with a positively scaled Poisson kernel. -/
theorem abs_integral_poissonConvolution_le {f : ℝ → ℝ} {C : ℝ}
    (hC : ∀ y, |f y| ≤ C) {c : ℝ} (hc : 0 < c) (x : ℝ) :
    |∫ v : ℝ, (c ^ (Module.finrank ℝ ℝ) * poissonKernel 1 (c • v)) • f (x - v)| ≤ C := by
  have hcinv : (0 : ℝ) < c⁻¹ := by positivity
  have hrw : ∀ v : ℝ, c ^ (Module.finrank ℝ ℝ) * poissonKernel 1 (c • v)
      = poissonKernel c⁻¹ v := by
    intro v
    rw [poissonKernel_scaling hcinv v]
    simp only [smul_eq_mul, Module.finrank_self, pow_one, inv_inv]
  have hne : Real.toNNReal c⁻¹ ≠ 0 :=
    fun h => absurd (Real.toNNReal_eq_zero.mp h) (not_le.mpr hcinv)
  have hKint : Integrable (fun v : ℝ => poissonKernel c⁻¹ v) := by
    have h := integrable_poissonKernel 0 (Real.toNNReal c⁻¹)
    rw [Real.coe_toNNReal _ hcinv.le] at h
    simpa using h
  have hmass : ∫ v : ℝ, poissonKernel c⁻¹ v = 1 := by
    have h := integral_poissonKernel_eq_one 0 hne
    rw [Real.coe_toNNReal _ hcinv.le] at h
    simpa using h
  have hbound : ∀ v : ℝ,
      ‖(c ^ (Module.finrank ℝ ℝ) * poissonKernel 1 (c • v)) • f (x - v)‖
        ≤ poissonKernel c⁻¹ v * C := by
    intro v
    rw [hrw v]
    have hn : 0 ≤ poissonKernel c⁻¹ v := poissonKernel_nonneg hcinv.le v
    rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hn]
    exact mul_le_mul_of_nonneg_left (hC (x - v)) hn
  have hle := norm_integral_le_of_norm_le (hKint.mul_const C)
    (Filter.Eventually.of_forall hbound)
  rw [integral_mul_const, hmass, one_mul, Real.norm_eq_abs] at hle
  exact hle

/-- For a finite measure and a bounded continuous integrable test function,
the integrals of its Poisson convolutions converge to its integral. -/
theorem tendsto_integral_poissonConvolution_measure {ν : Measure ℝ}
    [IsFiniteMeasure ν] {f : ℝ → ℝ} (hfi : Integrable f) (hfc : Continuous f)
    {C : ℝ} (hC : ∀ y, |f y| ≤ C) :
    Filter.Tendsto
      (fun c : ℝ => ∫ x : ℝ,
        (∫ v : ℝ, (c ^ (Module.finrank ℝ ℝ) * poissonKernel 1 (c • v)) • f (x - v)) ∂ν)
      Filter.atTop (nhds (∫ x : ℝ, f x ∂ν)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ => C) ?_ ?_
    (integrable_const C) ?_
  · exact Filter.Eventually.of_forall fun c =>
      (stronglyMeasurable_poissonConvolution hfc c).aestronglyMeasurable
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with c hc
    refine ae_of_all _ fun x => ?_
    simpa [Real.norm_eq_abs] using abs_integral_poissonConvolution_le hC hc x
  · exact ae_of_all _ fun x =>
      tendsto_poisson_convolution hfi hfc.continuousAt

/-! ### Uniqueness from the transform -/

/-- `P_η` is continuous for `η > 0`. -/
theorem continuous_poissonKernel {η : ℝ} (hη : 0 < η) :
    Continuous (poissonKernel η) := by
  have h : poissonKernel η = fun u : ℝ => η / (Real.pi * (u ^ 2 + η ^ 2)) := by
    funext u; unfold poissonKernel; ring
  rw [h]
  exact continuous_const.div (by fun_prop) fun u => by positivity

/-- At positive height, `P_η(u) ≤ (π η)⁻¹`. -/
theorem poissonKernel_le {η : ℝ} (hη : 0 < η) (u : ℝ) :
    poissonKernel η u ≤ (Real.pi * η)⁻¹ := by
  have hπ : 0 < Real.pi := Real.pi_pos
  unfold poissonKernel
  rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg u, hπ.le, hη.le]

/-- For a continuous integrable test function and a finite measure,
integrating the Poisson convolution against the measure equals integrating
the test function against `-π⁻¹ Im G` at the reciprocal scaling height. -/
theorem integral_poissonConvolution_eq_integral_im_cauchy {f : ℝ → ℝ}
    (hfc : Continuous f) (hfi : Integrable f) {c : ℝ} (hc : 0 < c)
    (ν : Measure ℝ) [IsFiniteMeasure ν] :
    ∫ x : ℝ, (∫ v : ℝ, (c ^ (Module.finrank ℝ ℝ) * poissonKernel 1 (c • v)) • f (x - v)) ∂ν
      = ∫ u : ℝ, f u * (-(Real.pi)⁻¹ * (cauchy ν ⟨u, c⁻¹⟩).im) := by
  have hcinv : (0 : ℝ) < c⁻¹ := by positivity
  set M : ℝ := (Real.pi * c⁻¹)⁻¹ with hM
  have hMnn : 0 ≤ M := by rw [hM]; positivity
  have hrw : ∀ v : ℝ, c ^ (Module.finrank ℝ ℝ) * poissonKernel 1 (c • v)
      = poissonKernel c⁻¹ v := by
    intro v
    rw [poissonKernel_scaling hcinv v]
    simp only [smul_eq_mul, Module.finrank_self, pow_one, inv_inv]
  -- Express the convolution using the kernel of the difference.
  have hA : ∀ x : ℝ,
      (∫ v : ℝ, (c ^ (Module.finrank ℝ ℝ) * poissonKernel 1 (c • v)) • f (x - v))
        = ∫ u : ℝ, poissonKernel c⁻¹ (x - u) * f u := by
    intro x
    have hfun : (fun v : ℝ => (c ^ (Module.finrank ℝ ℝ) * poissonKernel 1 (c • v)) • f (x - v))
        = fun v : ℝ => poissonKernel c⁻¹ v * f (x - v) := by
      funext v; rw [hrw v, smul_eq_mul]
    rw [hfun, ← integral_sub_left_eq_self
      (fun v : ℝ => poissonKernel c⁻¹ v * f (x - v)) volume x]
    simp only [sub_sub_cancel]
  -- Joint continuity gives joint measurability.
  have hcont : Continuous (fun p : ℝ × ℝ => poissonKernel c⁻¹ (p.1 - p.2) * f p.2) :=
    ((continuous_poissonKernel hcinv).comp (continuous_fst.sub continuous_snd)).mul
      (hfc.comp continuous_snd)
  have hptbd : ∀ p : ℝ × ℝ,
      ‖poissonKernel c⁻¹ (p.1 - p.2) * f p.2‖ ≤ M * ‖f p.2‖ := by
    intro p
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (poissonKernel_nonneg hcinv.le _), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (poissonKernel_le hcinv _) (abs_nonneg _)
  -- each slice is integrable, dominated by a constant multiple of `|f|`
  have hslice : ∀ x : ℝ,
      Integrable (fun u : ℝ => poissonKernel c⁻¹ (x - u) * f u) := by
    intro x
    refine Integrable.mono' (hfi.norm.const_mul M) ?_ (ae_of_all _ fun u => ?_)
    · exact (hcont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · exact hptbd (x, u)
  have hsliceInt : ∀ x : ℝ,
      ∫ u : ℝ, ‖poissonKernel c⁻¹ (x - u) * f u‖ ≤ M * ∫ u : ℝ, ‖f u‖ := by
    intro x
    rw [← integral_const_mul]
    refine integral_mono (hslice x).norm (hfi.norm.const_mul M) fun u => ?_
    exact hptbd (x, u)
  have huncurry : (Function.uncurry fun x u : ℝ => poissonKernel c⁻¹ (x - u) * f u)
      = fun p : ℝ × ℝ => poissonKernel c⁻¹ (p.1 - p.2) * f p.2 := rfl
  have hint : Integrable
      (Function.uncurry fun x u : ℝ => poissonKernel c⁻¹ (x - u) * f u) (ν.prod volume) := by
    rw [huncurry, integrable_prod_iff hcont.stronglyMeasurable.aestronglyMeasurable]
    refine ⟨ae_of_all _ hslice, ?_⟩
    refine Integrable.mono' (integrable_const (M * ∫ u : ℝ, ‖f u‖)) ?_
      (ae_of_all _ fun x => ?_)
    · exact (StronglyMeasurable.integral_prod_right'
        (f := fun p : ℝ × ℝ => ‖poissonKernel c⁻¹ (p.1 - p.2) * f p.2‖)
        hcont.norm.stronglyMeasurable).aestronglyMeasurable
    · rw [Real.norm_eq_abs,
        abs_of_nonneg (integral_nonneg fun u => norm_nonneg _)]
      exact hsliceInt x
  -- Interchange the integrals and apply the Poisson identity.
  simp only [hA]
  rw [integral_integral_swap hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  show (∫ x : ℝ, poissonKernel c⁻¹ (x - u) * f u ∂ν)
      = f u * (-(Real.pi)⁻¹ * (cauchy ν ⟨u, c⁻¹⟩).im)
  rw [integral_mul_const, ← neg_im_cauchy_eq_poisson_integral ν hcinv]
  ring

/-- Finite real measures with equal Cauchy transforms on the upper half-plane are equal. -/
theorem measure_eq_of_cauchy_eq {μ ν : Measure ℝ} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (h : ∀ z : ℂ, 0 < z.im → cauchy μ z = cauchy ν z) :
    μ = ν := by
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
  have hfc : Continuous (f : ℝ → ℝ) := f.continuous
  have hfs : HasCompactSupport (f : ℝ → ℝ) := f.hasCompactSupport
  have hfi : Integrable (f : ℝ → ℝ) := hfc.integrable_of_hasCompactSupport hfs
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ y : ℝ, |f y| ≤ C := by
    obtain ⟨C, hC⟩ := hfs.exists_bound_of_continuous hfc
    exact ⟨C, fun y => by simpa [Real.norm_eq_abs] using hC y⟩
  -- the two smoothed integrals agree at every height, because the transforms do
  have hstep : ∀ c : ℝ, 0 < c →
      (∫ x : ℝ, (∫ v : ℝ,
          (c ^ (Module.finrank ℝ ℝ) * poissonKernel 1 (c • v)) • f (x - v)) ∂μ)
        = ∫ x : ℝ, (∫ v : ℝ,
          (c ^ (Module.finrank ℝ ℝ) * poissonKernel 1 (c • v)) • f (x - v)) ∂ν := by
    intro c hc
    rw [integral_poissonConvolution_eq_integral_im_cauchy hfc hfi hc μ,
      integral_poissonConvolution_eq_integral_im_cauchy hfc hfi hc ν]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    show f u * (-(Real.pi)⁻¹ * (cauchy μ ⟨u, c⁻¹⟩).im)
        = f u * (-(Real.pi)⁻¹ * (cauchy ν ⟨u, c⁻¹⟩).im)
    have him : (0 : ℝ) < (⟨u, c⁻¹⟩ : ℂ).im := by
      show (0 : ℝ) < c⁻¹
      positivity
    rw [h ⟨u, c⁻¹⟩ him]
  -- both sides converge; the limits must agree
  have hμ := tendsto_integral_poissonConvolution_measure (ν := μ) hfi hfc hC
  have hν := tendsto_integral_poissonConvolution_measure (ν := ν) hfi hfc hC
  have heq : (fun c : ℝ => ∫ x : ℝ, (∫ v : ℝ,
        (c ^ (Module.finrank ℝ ℝ) * poissonKernel 1 (c • v)) • f (x - v)) ∂μ)
      =ᶠ[Filter.atTop] fun c : ℝ => ∫ x : ℝ, (∫ v : ℝ,
        (c ^ (Module.finrank ℝ ℝ) * poissonKernel 1 (c • v)) • f (x - v)) ∂ν := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with c hc using hstep c hc
  exact tendsto_nhds_unique (hμ.congr' heq) hν

/-- Finite real measures with equal Stieltjes transforms on the upper half-plane are equal. -/
theorem measure_eq_of_stieltjes_eq {μ ν : Measure ℝ} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν]
    (h : ∀ z : ℂ, 0 < z.im →
      AnisotropicLocalLaws.StieltjesTransform.stieltjes μ z
        = AnisotropicLocalLaws.StieltjesTransform.stieltjes ν z) :
    μ = ν :=
  measure_eq_of_cauchy_eq fun z hz => by
    rw [cauchy_eq_neg_stieltjes, cauchy_eq_neg_stieltjes, h z hz]

end AnisotropicLocalLaws.CauchyTransform
