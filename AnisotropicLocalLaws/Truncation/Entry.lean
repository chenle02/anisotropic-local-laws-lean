import AnisotropicLocalLaws.Fluctuation.TruncatedEntries

/-! # Truncating and normalizing one random entry

`NormalizedEntry` records centering, variance 1/n, and a fourth moment bound.
`truncE` cuts an entry at a threshold, centers it, and restores its variance.
`meanE_sq_le` bounds the centering error using the tail probability.
`truncE_law` proves the moment and support bounds when that probability is small enough.
-/

open MeasureTheory Filter Finset ProbabilityTheory
open scoped BigOperators

namespace AnisotropicLocalLaws

section Scalar
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A measurable centered entry with variance 1/n, integrable fourth power, and
fourth moment at most `C4/n²`. -/
structure NormalizedEntry (P : Measure Ω) (ξ : Ω → ℝ) (n : ℕ) (C4 : ℝ) : Prop where
  meas : Measurable ξ
  int4 : Integrable (fun ω => ξ ω ^ 4) P
  mean : ∫ ω, ξ ω ∂P = 0
  var : ∫ ω, ξ ω ^ 2 ∂P = (n : ℝ)⁻¹
  fourth : ∫ ω, ξ ω ^ 4 ∂P ≤ C4 / (n : ℝ) ^ 2

/-- `x 1(|x| ≤ t)`. -/
noncomputable def cutE (t x : ℝ) : ℝ := if |x| ≤ t then x else 0

/-- `E ž`, `ž = ξ 1(|ξ| ≤ t)`. -/
noncomputable def meanE (P : Measure Ω) (ξ : Ω → ℝ) (t : ℝ) : ℝ := ∫ ω, cutE t (ξ ω) ∂P

/-- `s = √(n Var ž)`. -/
noncomputable def sdE (P : Measure Ω) (ξ : Ω → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  √((n : ℝ) * variance (fun ω => cutE t (ξ ω)) P)

/-- The centered, variance-normalized truncation `(ž - E ž)/s`. -/
noncomputable def truncE (P : Measure Ω) (ξ : Ω → ℝ) (n : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  (cutE t (ξ ω) - meanE P ξ t) / sdE P ξ n t

theorem cutE_measurable (t : ℝ) : Measurable (cutE t) :=
  Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const) measurable_id
    measurable_const

theorem abs_cutE_le {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : |cutE t x| ≤ t := by
  unfold cutE; split_ifs with h
  · exact h
  · simpa using ht

theorem cutE_pow_four_le (t x : ℝ) : cutE t x ^ 4 ≤ x ^ 4 := by
  unfold cutE; split_ifs
  · exact le_rfl
  · rw [zero_pow (by norm_num)]; positivity

/-- The indicator of the tail, as a real function. -/
noncomputable def tailI (t x : ℝ) : ℝ := if |x| ≤ t then 0 else 1

theorem tailI_measurable (t : ℝ) : Measurable (tailI t) :=
  Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const) measurable_const
    measurable_const

theorem tailI_sq (t x : ℝ) : tailI t x ^ 2 = tailI t x := by
  unfold tailI; split_ifs <;> norm_num

theorem tailI_mem (t x : ℝ) : 0 ≤ tailI t x ∧ tailI t x ≤ 1 := by
  unfold tailI; split_ifs <;> norm_num

/-- Cauchy-Schwarz for real integrals. -/
theorem sq_integral_mul_le_gen {f g : Ω → ℝ} (hff : Integrable (fun t => f t ^ 2) P)
    (hgg : Integrable (fun t => g t ^ 2) P) (hfg : Integrable (fun t => f t * g t) P) :
    (∫ t, f t * g t ∂P) ^ 2 ≤ (∫ t, f t ^ 2 ∂P) * ∫ t, g t ^ 2 ∂P := by
  have key : ∀ x : ℝ, 0 ≤ (∫ t, f t ^ 2 ∂P) * (x * x) + (2 * ∫ t, f t * g t ∂P) * x
      + ∫ t, g t ^ 2 ∂P := by
    intro x
    have hi : ∫ t, (x * f t + g t) ^ 2 ∂P = (∫ t, f t ^ 2 ∂P) * (x * x)
        + (2 * ∫ t, f t * g t ∂P) * x + ∫ t, g t ^ 2 ∂P := by
      have hpt : ∀ t, (x * f t + g t) ^ 2 = x * x * f t ^ 2 + 2 * x * (f t * g t) + g t ^ 2 := by
        intro t; ring
      simp_rw [hpt]
      have i1 : Integrable (fun t => x * x * f t ^ 2) P := hff.const_mul _
      have i2 : Integrable (fun t => 2 * x * (f t * g t)) P := hfg.const_mul _
      have i12 : Integrable (fun t => x * x * f t ^ 2 + 2 * x * (f t * g t)) P := i1.add i2
      rw [integral_add i12 hgg, integral_add i1 i2, integral_const_mul, integral_const_mul]
      ring
    rw [← hi]
    exact integral_nonneg fun t => sq_nonneg _
  have := discrim_le_zero key
  unfold discrim at this
  nlinarith

variable [IsProbabilityMeasure P] {ξ : Ω → ℝ} {n : ℕ} {C4 t : ℝ}

theorem NormalizedEntry.int2 (H : NormalizedEntry P ξ n C4) : Integrable (fun ω => ξ ω ^ 2) P := by
  refine Integrable.mono' (g := fun ω => 1 + ξ ω ^ 4) ((integrable_const 1).add H.int4)
    (H.meas.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg (ξ ω ^ 2 - 1), sq_nonneg (ξ ω ^ 2)]

theorem NormalizedEntry.int1 (H : NormalizedEntry P ξ n C4) : Integrable ξ P := by
  refine Integrable.mono' (g := fun ω => 1 + ξ ω ^ 2) ((integrable_const 1).add H.int2)
    H.meas.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]
  nlinarith [sq_nonneg (|ξ ω| - 1), sq_abs (ξ ω), abs_nonneg (ξ ω)]

/-- `C₄ ≥ 1`, because `(E z²)² ≤ E z⁴`. -/
theorem NormalizedEntry.one_le (H : NormalizedEntry P ξ n C4) (hn : 1 ≤ n) : 1 ≤ C4 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h := sq_integral_mul_le_gen (P := P) (f := fun ω => ξ ω ^ 2) (g := fun _ => (1 : ℝ))
    (by simpa [← pow_mul] using H.int4) (integrable_const _) (by simpa using H.int2)
  simp only [mul_one, ← pow_mul, one_pow, integral_const, probReal_univ, smul_eq_mul, H.var] at h
  have h2 := h.trans H.fourth
  rw [inv_pow, inv_eq_one_div] at h2
  exact (div_le_div_iff_of_pos_right (by positivity)).mp h2

omit [IsProbabilityMeasure P] in
theorem integral_tailI (hξ : Measurable ξ) :
    ∫ ω, tailI t (ξ ω) ∂P = P.real {ω | t < |ξ ω|} := by
  have hs : MeasurableSet {ω | t < |ξ ω|} := measurableSet_lt measurable_const (continuous_abs.measurable.comp hξ)
  rw [← integral_indicator_one hs]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  by_cases h : |ξ ω| ≤ t
  · simp [tailI, h]
  · simp [tailI, h, lt_of_not_ge h]

theorem tail_int (H : NormalizedEntry P ξ n C4) :
    Integrable (fun ω => tailI t (ξ ω)) P ∧ Integrable (fun ω => ξ ω * tailI t (ξ ω)) P ∧
      Integrable (fun ω => ξ ω ^ 2 * tailI t (ξ ω)) P := by
  have hm := (tailI_measurable t).comp H.meas
  have hb : ∀ᵐ ω ∂P, ‖tailI t (ξ ω)‖ ≤ 1 := Eventually.of_forall fun ω => by
    rw [Real.norm_of_nonneg (tailI_mem t _).1]; exact (tailI_mem t _).2
  exact ⟨(integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable hb,
    H.int1.mul_bdd hm.aestronglyMeasurable hb, H.int2.mul_bdd hm.aestronglyMeasurable hb⟩

/-- `|E ž|² ≤ δ/n`, `δ = P(|z| > t)`. -/
theorem meanE_sq_le (H : NormalizedEntry P ξ n C4) :
    meanE P ξ t ^ 2 ≤ (n : ℝ)⁻¹ * P.real {ω | t < |ξ ω|} := by
  obtain ⟨i0, i1, _⟩ := tail_int (t := t) H
  have e : meanE P ξ t = -∫ ω, ξ ω * tailI t (ξ ω) ∂P := by
    have : ∀ ω, cutE t (ξ ω) = ξ ω - ξ ω * tailI t (ξ ω) := fun ω => by
      unfold cutE tailI; split_ifs <;> simp
    unfold meanE
    simp_rw [this]
    rw [integral_sub H.int1 i1, H.mean, zero_sub]
  rw [e, neg_sq, ← H.var, ← integral_tailI H.meas]
  have h := sq_integral_mul_le_gen (P := P) (f := ξ) (g := fun ω => tailI t (ξ ω)) H.int2
    (by simpa only [tailI_sq] using i0) i1
  simpa only [tailI_sq] using h

/-- `n E z² 1(|z| > t) ≤ √(C₄ δ)`. -/
theorem tail_second_le (H : NormalizedEntry P ξ n C4) (hn : 1 ≤ n) :
    (n : ℝ) * ∫ ω, ξ ω ^ 2 * tailI t (ξ ω) ∂P ≤ √(C4 * P.real {ω | t < |ξ ω|}) := by
  obtain ⟨i0, _, i2⟩ := tail_int (t := t) H
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h := sq_integral_mul_le_gen (P := P) (f := fun ω => ξ ω ^ 2)
    (g := fun ω => tailI t (ξ ω)) (by simpa [← pow_mul] using H.int4)
    (by simpa only [tailI_sq] using i0) i2
  simp only [tailI_sq, ← pow_mul, integral_tailI H.meas] at h
  refine Real.le_sqrt_of_sq_le ?_
  have h2 := h.trans (mul_le_mul_of_nonneg_right H.fourth measureReal_nonneg)
  calc ((n : ℝ) * ∫ ω, ξ ω ^ 2 * tailI t (ξ ω) ∂P) ^ 2
      = (n : ℝ) ^ 2 * (∫ ω, ξ ω ^ 2 * tailI t (ξ ω) ∂P) ^ 2 := by ring
    _ ≤ (n : ℝ) ^ 2 * (C4 / (n : ℝ) ^ 2 * P.real {ω | t < |ξ ω|}) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by field_simp

theorem cutE_memLp (hξ : Measurable ξ) (ht : 0 ≤ t) : MemLp (fun ω => cutE t (ξ ω)) 2 P :=
  MemLp.of_bound ((cutE_measurable t).comp hξ).aestronglyMeasurable t
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact abs_cutE_le ht _)

/-- `n Var ž = 1 - n E z² 1(|z| > t) - n (E ž)²`. -/
theorem n_var_cut (H : NormalizedEntry P ξ n C4) (hn : 1 ≤ n) (ht : 0 ≤ t) :
    (n : ℝ) * variance (fun ω => cutE t (ξ ω)) P =
      1 - n * ∫ ω, ξ ω ^ 2 * tailI t (ξ ω) ∂P - n * meanE P ξ t ^ 2 := by
  obtain ⟨_, _, i2⟩ := tail_int (t := t) H
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have e : ∀ ω, cutE t (ξ ω) ^ 2 = ξ ω ^ 2 - ξ ω ^ 2 * tailI t (ξ ω) := fun ω => by
    unfold cutE tailI; split_ifs <;> simp
  rw [variance_eq_sub (cutE_memLp H.meas ht)]
  simp only [Pi.pow_apply, e]
  rw [integral_sub H.int2 i2, H.var]
  unfold meanE
  field_simp

theorem sdE_sq (H : NormalizedEntry P ξ n C4) (hn : 1 ≤ n) (ht : 0 ≤ t) :
    sdE P ξ n t ^ 2 = 1 - n * ∫ ω, ξ ω ^ 2 * tailI t (ξ ω) ∂P - n * meanE P ξ t ^ 2 := by
  rw [← n_var_cut H hn ht]
  exact Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg n) (variance_nonneg _ _))

theorem sdE_sq_le_one (H : NormalizedEntry P ξ n C4) (hn : 1 ≤ n) (ht : 0 ≤ t) :
    sdE P ξ n t ^ 2 ≤ 1 := by
  rw [sdE_sq H hn ht]
  have h1 : 0 ≤ ∫ ω, ξ ω ^ 2 * tailI t (ξ ω) ∂P :=
    integral_nonneg fun ω => mul_nonneg (sq_nonneg _) (tailI_mem t _).1
  have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [mul_nonneg h2 h1, mul_nonneg h2 (sq_nonneg (meanE P ξ t))]

/-- `1 - s² ≤ √(C₄δ) + δ`. -/
theorem one_sub_sdE_sq_le (H : NormalizedEntry P ξ n C4) (hn : 1 ≤ n) (ht : 0 ≤ t) :
    1 - sdE P ξ n t ^ 2 ≤ √(C4 * P.real {ω | t < |ξ ω|}) + P.real {ω | t < |ξ ω|} := by
  rw [sdE_sq H hn ht]
  have h1 := tail_second_le (t := t) H hn
  have h2 := meanE_sq_le (t := t) H
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h3 : (n : ℝ) * meanE P ξ t ^ 2 ≤ P.real {ω | t < |ξ ω|} := by
    rw [← div_eq_inv_mul, le_div_iff₀ hn0] at h2; linarith
  linarith

/-- `|s - 1| ≤ √(C₄δ) + δ`. -/
theorem abs_sdE_sub_one_le (H : NormalizedEntry P ξ n C4) (hn : 1 ≤ n) (ht : 0 ≤ t) :
    |sdE P ξ n t - 1| ≤ √(C4 * P.real {ω | t < |ξ ω|}) + P.real {ω | t < |ξ ω|} := by
  have h1 := one_sub_sdE_sq_le (t := t) H hn ht
  have h2 := sdE_sq_le_one (t := t) H hn ht
  have h0 : 0 ≤ sdE P ξ n t := Real.sqrt_nonneg _
  have h3 : sdE P ξ n t ≤ 1 := by nlinarith
  rw [abs_of_nonpos (by linarith)]
  nlinarith

/-- The fourth power of a difference is at most eight times the sum of fourth powers. -/
theorem sub_pow_four_le (a m : ℝ) : (a - m) ^ 4 ≤ 8 * (a ^ 4 + m ^ 4) := by
  nlinarith [sq_nonneg (a + m), sq_nonneg (a ^ 2 - m ^ 2), sq_nonneg ((a - m) ^ 2 - (a + m) ^ 2),
    sq_nonneg (a - m), mul_nonneg (sq_nonneg (a + m)) (sq_nonneg (a - m)), sq_nonneg ((a + m) ^ 2)]

omit [IsProbabilityMeasure P] in
theorem truncE_measurable (hξ : Measurable ξ) : Measurable (truncE P ξ n t) :=
  (((cutE_measurable t).comp hξ).sub_const _).div_const _

/-- If `√(C4 δ) + δ ≤ 1/4` for the tail probability δ, the normalized truncation
is centered, has variance 1/n and fourth moment at most `16 C4/n²`, and is bounded by 3t. -/
theorem truncE_law (H : NormalizedEntry P ξ n C4) (hn : 1 ≤ n) (ht : 0 ≤ t)
    (hδ : √(C4 * P.real {ω | t < |ξ ω|}) + P.real {ω | t < |ξ ω|} ≤ 1 / 4) :
    NormalizedEntry P (truncE P ξ n t) n (16 * C4) ∧ ∀ ω, |truncE P ξ n t ω| ≤ 3 * t := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hC := H.one_le hn
  set δ := P.real {ω | t < |ξ ω|}
  have hδ0 : 0 ≤ δ := measureReal_nonneg
  have hs2 : 3 / 4 ≤ sdE P ξ n t ^ 2 := by linarith [one_sub_sdE_sq_le (t := t) H hn ht]
  have hs0 : 0 ≤ sdE P ξ n t := Real.sqrt_nonneg _
  have hs : 2 / 3 ≤ sdE P ξ n t := by nlinarith
  have hsp : 0 < sdE P ξ n t := by linarith
  have hm := truncE_measurable (P := P) (n := n) (t := t) H.meas
  have hcm := ((cutE_measurable t).comp H.meas)
  have hci : Integrable (fun ω => cutE t (ξ ω)) P :=
    (cutE_memLp H.meas ht).integrable (by norm_num)
  have hmean : |meanE P ξ t| ≤ t := by
    have h := norm_integral_le_of_norm_le_const (μ := P) (f := fun ω => cutE t (ξ ω)) (C := t)
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact abs_cutE_le ht _)
    simpa [meanE] using h
  have hbd : ∀ ω, |truncE P ξ n t ω| ≤ 3 * t := fun ω => by
    unfold truncE
    rw [abs_div, abs_of_pos hsp, div_le_iff₀ hsp]
    have h1 := abs_sub (cutE t (ξ ω)) (meanE P ξ t)
    have h2 := abs_cutE_le ht (ξ ω)
    nlinarith
  have hc4 : Integrable (fun ω => cutE t (ξ ω) ^ 4) P :=
    H.int4.mono' (hcm.pow_const 4).aestronglyMeasurable (Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (by positivity)]; exact cutE_pow_four_le t _)
  have hi4 : Integrable (fun ω => truncE P ξ n t ω ^ 4) P := by
    refine Integrable.mono' (integrable_const ((3 * t) ^ 4)) (hm.pow_const 4).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [norm_pow, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hbd ω) 4
  refine ⟨⟨hm, hi4, ?_, ?_, ?_⟩, hbd⟩
  · unfold truncE
    rw [integral_div, integral_sub hci (integrable_const _)]
    simp [meanE]
  · have e : ∀ ω, truncE P ξ n t ω ^ 2 =
        (cutE t (ξ ω) - meanE P ξ t) ^ 2 / sdE P ξ n t ^ 2 := fun ω => div_pow _ _ _
    simp_rw [e]
    rw [integral_div]
    have hv : ∫ ω, (cutE t (ξ ω) - meanE P ξ t) ^ 2 ∂P = variance (fun ω => cutE t (ξ ω)) P :=
      (variance_eq_integral hcm.aemeasurable).symm
    have hsq : sdE P ξ n t ^ 2 = n * variance (fun ω => cutE t (ξ ω)) P :=
      Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg n) (variance_nonneg _ _))
    rw [hv]
    have hv0 : variance (fun ω => cutE t (ξ ω)) P ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hsq; nlinarith
    rw [hsq]
    field_simp
  · have hle : ∀ ω, truncE P ξ n t ω ^ 4 ≤
        (8 / sdE P ξ n t ^ 4) * (ξ ω ^ 4 + meanE P ξ t ^ 4) := fun ω => by
      unfold truncE
      rw [div_pow, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ((sub_pow_four_le _ _).trans ?_) (by positivity)
      have := cutE_pow_four_le t (ξ ω)
      linarith
    have hI := integral_mono hi4 ((H.int4.add (integrable_const _)).const_mul _) hle
    refine hI.trans ?_
    simp only [Pi.add_apply]
    rw [integral_const_mul, integral_add H.int4 (integrable_const _), integral_const,
      probReal_univ, one_smul]
    have hm4 : meanE P ξ t ^ 4 ≤ C4 / (n : ℝ) ^ 2 * δ ^ 2 := by
      have h2 := meanE_sq_le (t := t) H
      calc meanE P ξ t ^ 4 = (meanE P ξ t ^ 2) ^ 2 := by ring
        _ ≤ ((n : ℝ)⁻¹ * δ) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h2 2
        _ = 1 / (n : ℝ) ^ 2 * δ ^ 2 := by rw [mul_pow, inv_pow, one_div]
        _ ≤ _ := by gcongr
    have hδ4 : δ ≤ 1 / 4 := by linarith [Real.sqrt_nonneg (C4 * δ)]
    have hs4 : 9 / 16 ≤ sdE P ξ n t ^ 4 := by
      calc (9 / 16 : ℝ) = (3 / 4) ^ 2 := by norm_num
        _ ≤ (sdE P ξ n t ^ 2) ^ 2 := pow_le_pow_left₀ (by norm_num) hs2 2
        _ = _ := by ring
    have hq : 0 ≤ C4 / (n : ℝ) ^ 2 := by positivity
    have h5 : ∫ ω, ξ ω ^ 4 ∂P + meanE P ξ t ^ 4 ≤ C4 / (n : ℝ) ^ 2 * (1 + 1 / 16) := by
      have : δ ^ 2 ≤ 1 / 16 := by nlinarith
      nlinarith [H.fourth, mul_le_mul_of_nonneg_left this hq]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc 8 * (∫ ω, ξ ω ^ 4 ∂P + meanE P ξ t ^ 4)
        ≤ 16 * (C4 / (n : ℝ) ^ 2) * (9 / 16) := by nlinarith
      _ ≤ 16 * (C4 / (n : ℝ) ^ 2) * sdE P ξ n t ^ 4 := by gcongr
      _ = _ := by ring

end Scalar

end AnisotropicLocalLaws
