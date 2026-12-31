import AnisotropicLocalLaws.Stieltjes.HelfferSjostrandFormula

/-! # A Helffer-Sjostrand bound for differences of measures

`absLine` integrates the absolute transform against an absolute test function.
`T1_eq` and `T3_eq` interchange the integrals in the upper-height and derivative terms.
`hs_bound` bounds a difference of test-function integrals by three transform integrals
for compactly supported `C²` tests and a cutoff height in `(0, 1]`.
-/

open MeasureTheory Filter Set Topology
open AnisotropicLocalLaws.StieltjesTransform (stieltjes)

namespace AnisotropicLocalLaws

/-- `N_G(η) = ∫ |G(x)| |s(x + iη)| dx`. -/
noncomputable def absLine (s : ℂ → ℂ) (G : ℝ → ℝ) (η : ℝ) : ℝ :=
  ∫ x : ℝ, |G x| * ‖s ⟨x, η⟩‖

section Strip
variable {s : ℂ → ℂ} {M : ℝ} {G w : ℝ → ℝ} {a b : ℝ}

theorem absLine_nonneg (s : ℂ → ℂ) (G : ℝ → ℝ) (η : ℝ) : 0 ≤ absLine s G η :=
  integral_nonneg fun _ => by positivity

theorem continuousOn_absKernel (h : HalfPlaneBd s M) (hG : Continuous G) (hw : Continuous w) :
    ContinuousOn (fun q : ℝ × ℝ => w q.2 * (|G q.1| * ‖s ⟨q.1, q.2⟩‖)) (univ ×ˢ Ioi 0) :=
  (hw.comp continuous_snd).continuousOn.mul
    ((hG.comp continuous_fst).abs.continuousOn.mul h.continuousOn.norm)

theorem absKernel_dom (h : HalfPlaneBd s M) (hG : Continuous G) (hGs : HasCompactSupport G)
    (hw : Continuous w) (ha : 0 < a) : ∃ D : ℝ → ℝ, Integrable D ∧
      ∀ x, ∀ η ∈ Ioc a b, |w η * (|G x| * ‖s ⟨x, η⟩‖)| ≤ D x := by
  obtain ⟨W, hW⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b) hw.continuousOn
  refine ⟨fun x => |G x| * (W * (M / a)),
    (hG.integrable_of_hasCompactSupport hGs).abs.mul_const _, fun x η hη => ?_⟩
  have h1 : ‖s ⟨x, η⟩‖ ≤ M / a := (h.bd ⟨x, η⟩ (ha.trans hη.1)).trans
    (div_le_div_of_nonneg_left h.nonneg ha hη.1.le)
  have h2 : |w η| ≤ W := hW η ⟨hη.1.le, hη.2⟩
  rw [abs_mul, abs_mul, abs_abs, abs_norm, mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul h2 h1 (norm_nonneg _) ((abs_nonneg _).trans h2)) (abs_nonneg _)

theorem swap_absLine (h : HalfPlaneBd s M) (hG : Continuous G) (hGs : HasCompactSupport G)
    (hw : Continuous w) (ha : 0 < a) (hab : a ≤ b) :
    (∫ x : ℝ, ∫ η in a..b, w η * (|G x| * ‖s ⟨x, η⟩‖)) = ∫ η in a..b, w η * absLine s G η := by
  obtain ⟨D, hD, hb⟩ := absKernel_dom (b := b) h hG hGs hw ha
  rw [swap_strip (φ := fun q : ℝ × ℝ => w q.2 * (|G q.1| * ‖s ⟨q.1, q.2⟩‖)) ha.le hab
    (continuousOn_absKernel h hG hw) hD hb]
  simp only [integral_const_mul, absLine]

theorem integrable_absKernel_left (h : HalfPlaneBd s M) (hG : Continuous G)
    (hGs : HasCompactSupport G) (hw : Continuous w) (ha : 0 < a) (hab : a ≤ b) :
    Integrable fun x : ℝ => ∫ η in a..b, w η * (|G x| * ‖s ⟨x, η⟩‖) := by
  obtain ⟨D, hD, hb⟩ := absKernel_dom (b := b) h hG hGs hw ha
  simp only [intervalIntegral.integral_of_le hab]
  exact (integrable_strip (φ := fun q : ℝ × ℝ => w q.2 * (|G q.1| * ‖s ⟨q.1, q.2⟩‖)) ha.le
    (continuousOn_absKernel h hG hw) hD hb).integral_prod_left

theorem intervalIntegrable_absLine (h : HalfPlaneBd s M) (hG : Continuous G)
    (hGs : HasCompactSupport G) (hw : Continuous w) (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun η => w η * absLine s G η) volume a b := by
  obtain ⟨D, hD, hb⟩ := absKernel_dom (b := b) h hG hGs hw ha
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have h1 := (integrable_strip (φ := fun q : ℝ × ℝ => w q.2 * (|G q.1| * ‖s ⟨q.1, q.2⟩‖)) ha.le
    (continuousOn_absKernel h hG hw) hD hb).integral_prod_right
  simp only [integral_const_mul] at h1
  exact h1

theorem intervalIntegrable_kernel (h : HalfPlaneBd s M) (hw : Continuous w) (c x : ℝ) (ha : 0 < a)
    (hab : a ≤ b) : IntervalIntegrable (fun η => w η * (c * ‖s ⟨x, η⟩‖)) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le hab]
  refine hw.continuousOn.mul (continuousOn_const.mul (ContinuousOn.norm fun η hη => ?_))
  have hη : 0 < η := ha.trans_le hη.1
  exact ((h.diff ⟨x, η⟩ hη).hasDerivAt.scomp η
    (hasDerivAt_mk_im x η)).continuousAt.continuousWithinAt

/-- The height-weighted imaginary horizontal integral is bounded by
the double integral of `η |G(x)| |Im s(x + iη)|`. -/
theorem abs_integral_mul_im_le (h : HalfPlaneBd s M) (hG : Continuous G)
    (hGs : HasCompactSupport G) (hb : 0 ≤ b) :
    |∫ η in (0 : ℝ)..b, η * (lineInt s G η).im| ≤
      ∫ x : ℝ, ∫ η in (0 : ℝ)..b, η * |G x| * |(s ⟨x, η⟩).im| := by
  have hc : ContinuousOn (fun q : ℝ × ℝ => q.2 * |G q.1| * |(s ⟨q.1, q.2⟩).im|)
      (univ ×ˢ Ioi 0) :=
    (continuous_snd.mul (hG.comp continuous_fst).abs).continuousOn.mul
      (Complex.continuous_im.comp_continuousOn h.continuousOn).abs
  have hD : Integrable fun x => |G x| * M :=
    (hG.integrable_of_hasCompactSupport hGs).abs.mul_const _
  have hbd : ∀ x, ∀ η ∈ Ioc 0 b, ‖η * |G x| * |(s ⟨x, η⟩).im|‖ ≤ |G x| * M := by
    intro x η hη
    have hη : 0 < η := hη.1
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_abs, abs_abs, abs_of_pos hη, mul_assoc,
      mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc η * |(s ⟨x, η⟩).im| ≤ η * (M / η) :=
          mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans (h.bd ⟨x, η⟩ hη)) hη.le
      _ = M := mul_div_cancel₀ _ hη.ne'
  rw [swap_strip (φ := fun q : ℝ × ℝ => q.2 * |G q.1| * |(s ⟨q.1, q.2⟩).im|) le_rfl hb hc hD hbd]
  have hI := (integrable_strip (φ := fun q : ℝ × ℝ => q.2 * |G q.1| * |(s ⟨q.1, q.2⟩).im|)
    le_rfl hc hD hbd).integral_prod_right
  refine intervalIntegral.norm_integral_le_of_norm_le (f := fun η => η * (lineInt s G η).im) hb
    (Eventually.of_forall fun η hη => ?_) ?_
  · have hη : 0 < η := hη.1
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hη]
    simp only [mul_assoc, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (abs_im_lineInt_le h hG hGs hη) hη.le
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb]
    exact hI

end Strip

section Main
variable {s : ℂ → ℂ} {M : ℝ} {g : ℝ → ℝ} {η₀ : ℝ}

/-- The boundary term at height `η₀`, averaged over the upper end `t ∈ [1, 2]`. -/
theorem abs_im_lineInt_le_avg (h : HalfPlaneBd s M) (hg : ContDiff ℝ 1 g)
    (hgs : HasCompactSupport g) (h0 : 0 < η₀) (h1 : η₀ ≤ 1) :
    |(lineInt s g η₀).im| ≤ (∫ η in (1 : ℝ)..2, absLine s g η) +
      (∫ η in (1 : ℝ)..2, absLine s (deriv g) η) + ∫ η in η₀..1, absLine s (deriv g) η := by
  have hc := hg.continuous
  have hc' : Continuous (deriv g) := hg.continuous_deriv le_rfl
  have I : ∀ {G : ℝ → ℝ}, Continuous G → HasCompactSupport G → ∀ {a b : ℝ}, 0 < a → a ≤ b →
      IntervalIntegrable (absLine s G) volume a b := fun hG hGs _ _ ha hab => by
    simpa using intervalIntegrable_absLine h hG hGs (continuous_const (y := (1 : ℝ))) ha hab
  have hpt : ∀ t ∈ Icc (1 : ℝ) 2, |(lineInt s g η₀).im| ≤ absLine s g t +
      ((∫ η in (1 : ℝ)..2, absLine s (deriv g) η) + ∫ η in η₀..1, absLine s (deriv g) η) := by
    intro t ht
    have ht0 : η₀ ≤ t := h1.trans ht.1
    rw [lineInt_im_sub h hg hgs h0 ht0]
    have e1 : |(lineInt s g t).im| ≤ absLine s g t :=
      (Complex.abs_im_le_norm _).trans (norm_lineInt_le s g t)
    have e2 : |∫ η in η₀..t, (lineInt s (deriv g) η).re| ≤
        ∫ η in η₀..t, absLine s (deriv g) η :=
      intervalIntegral.norm_integral_le_of_norm_le (f := fun η => (lineInt s (deriv g) η).re)
        ht0 (Eventually.of_forall fun η _ => (Complex.abs_re_le_norm _).trans
          (norm_lineInt_le s _ η)) (I hc' hgs.deriv h0 ht0)
    have e3 : ∫ η in η₀..t, absLine s (deriv g) η ≤ ∫ η in η₀..2, absLine s (deriv g) η :=
      intervalIntegral.integral_mono_interval le_rfl ht0 ht.2
        (Eventually.of_forall fun η => absLine_nonneg s _ η)
        (I hc' hgs.deriv h0 (h1.trans one_le_two))
    have e4 := intervalIntegral.integral_add_adjacent_intervals (I hc' hgs.deriv h0 h1)
      (I hc' hgs.deriv one_pos one_le_two)
    linarith [abs_add_le (lineInt s g t).im (∫ η in η₀..t, (lineInt s (deriv g) η).re)]
  have hm := intervalIntegral.integral_mono_on (one_le_two (α := ℝ))
    (intervalIntegrable_const (c := |(lineInt s g η₀).im|))
    ((I hc hgs one_pos one_le_two).add intervalIntegrable_const) hpt
  rw [intervalIntegral.integral_add (I hc hgs one_pos one_le_two) intervalIntegrable_const,
    intervalIntegral.integral_const, intervalIntegral.integral_const] at hm
  norm_num at hm
  linarith

/-- The upper-height integral with weight `|g| + η |g′|` equals
the corresponding sum of height integrals of absolute horizontal integrals. -/
theorem T1_eq (h : HalfPlaneBd s M) (hg : ContDiff ℝ 1 g) (hgs : HasCompactSupport g) :
    (∫ x : ℝ, ∫ η in (1 : ℝ)..2, (|g x| + η * |deriv g x|) * ‖s ⟨x, η⟩‖) =
      (∫ η in (1 : ℝ)..2, absLine s g η) + ∫ η in (1 : ℝ)..2, η * absLine s (deriv g) η := by
  have hc := hg.continuous
  have hc' : Continuous (deriv g) := hg.continuous_deriv le_rfl
  have c1 : Continuous fun _ : ℝ => (1 : ℝ) := continuous_const
  have e1 := swap_absLine h hc hgs c1 one_pos one_le_two
  have e2 := swap_absLine h hc' hgs.deriv continuous_id one_pos one_le_two
  simp only [one_mul, id] at e1 e2
  rw [← e1, ← e2, ← integral_add]
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have i1 := intervalIntegrable_kernel h c1 |g x| x one_pos one_le_two
    have i2 := intervalIntegrable_kernel h continuous_id |deriv g x| x one_pos one_le_two
    simp only [one_mul, id] at i1 i2
    simp only [← intervalIntegral.integral_add i1 i2]
    exact intervalIntegral.integral_congr fun η _ => by ring
  · simpa using integrable_absKernel_left h hc hgs c1 one_pos one_le_two
  · exact integrable_absKernel_left h hc' hgs.deriv continuous_id one_pos one_le_two

/-- The derivative-weighted boundary and strip integrals equal
`η₀ * absLine s g′ η₀` plus the weighted height integral of `absLine s g′`. -/
theorem T3_eq (h : HalfPlaneBd s M) (hg : ContDiff ℝ 1 g) (hgs : HasCompactSupport g)
    {w : ℝ → ℝ} (hw : Continuous w) {b : ℝ} (h0 : 0 < η₀) (h1 : η₀ ≤ b) :
    (∫ x : ℝ, |deriv g x| * (η₀ * ‖s ⟨x, η₀⟩‖ + ∫ η in η₀..b, w η * ‖s ⟨x, η⟩‖)) =
      η₀ * absLine s (deriv g) η₀ + ∫ η in η₀..b, w η * absLine s (deriv g) η := by
  have hc' : Continuous (deriv g) := hg.continuous_deriv le_rfl
  rw [← swap_absLine h hc' hgs.deriv hw h0 h1, absLine, ← integral_const_mul, ← integral_add
    ((h.integrable_abs hc' hgs.deriv h0).const_mul _)
    (integrable_absKernel_left h hc' hgs.deriv hw h0 h1)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [mul_add, ← intervalIntegral.integral_const_mul]
  congr 1
  · ring
  · exact intervalIntegral.integral_congr fun η _ => by ring

variable {μ₁ μ₂ : Measure ℝ} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]

/-- For a compactly supported `C²` test and the difference of two finite
Stieltjes transforms, `π` times the absolute difference of the test integrals
is bounded by the upper-height, small-height, and derivative strip integrals below. -/
theorem hs_bound (hs : ∀ z : ℂ, 0 < z.im → s z = stieltjes μ₁ z - stieltjes μ₂ z)
    (hg : ContDiff ℝ 2 g) (hgs : HasCompactSupport g) (h0 : 0 < η₀) (h1 : η₀ ≤ 1) :
    Real.pi * |∫ x, g x ∂μ₁ - ∫ x, g x ∂μ₂| ≤
      (∫ x : ℝ, ∫ η in (1 : ℝ)..2, (|g x| + η * |deriv g x|) * ‖s ⟨x, η⟩‖) +
      (∫ x : ℝ, ∫ η in (0 : ℝ)..η₀, η * |deriv (deriv g) x| * |(s ⟨x, η⟩).im|) +
      ∫ x : ℝ, |deriv g x| * (η₀ * ‖s ⟨x, η₀⟩‖ + ∫ η in η₀..1, ‖s ⟨x, η⟩‖) := by
  have h := halfPlaneBd_diff hs
  have hg1 : ContDiff ℝ 1 g := hg.of_le one_le_two
  have hc' := (contDiff_one_deriv hg).continuous
  have hc'' : Continuous (deriv (deriv g)) := (contDiff_one_deriv hg).continuous_deriv le_rfl
  have c1 : Continuous fun _ : ℝ => (1 : ℝ) := continuous_const
  have t3 := T3_eq h hg1 hgs c1 h0 h1
  simp only [one_mul] at t3
  have t2 := abs_integral_mul_im_le h hc'' hgs.deriv.deriv h0.le
  have b1 := abs_im_lineInt_le_avg h hg1 hgs h0 h1
  have b2 : |η₀ * (lineInt s (deriv g) η₀).re| ≤ η₀ * absLine s (deriv g) η₀ := by
    rw [abs_mul, abs_of_pos h0]
    exact mul_le_mul_of_nonneg_left
      ((Complex.abs_re_le_norm _).trans (norm_lineInt_le s _ η₀)) h0.le
  have b3 : ∫ η in (1 : ℝ)..2, absLine s (deriv g) η ≤
      ∫ η in (1 : ℝ)..2, η * absLine s (deriv g) η := by
    refine intervalIntegral.integral_mono_on one_le_two ?_
      (intervalIntegrable_absLine h hc' hgs.deriv continuous_id one_pos one_le_two) fun η hη =>
        le_mul_of_one_le_left (absLine_nonneg s _ η) hη.1
    simpa using intervalIntegrable_absLine h hc' hgs.deriv c1 one_pos one_le_two
  rw [T1_eq h hg1 hgs, t3, ← abs_of_pos Real.pi_pos, ← abs_mul, hs_formula hs hg hgs h0, hsPsi]
  have a1 := abs_sub ((lineInt s g η₀).im + η₀ * (lineInt s (deriv g) η₀).re)
    (∫ η in (0 : ℝ)..η₀, η * (lineInt s (deriv (deriv g)) η).im)
  have a2 := abs_add_le (lineInt s g η₀).im (η₀ * (lineInt s (deriv g) η₀).re)
  linarith

end Main

end AnisotropicLocalLaws
