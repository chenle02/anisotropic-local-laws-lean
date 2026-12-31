import AnisotropicLocalLaws.Dyson.LimitingMeasure

/-! # Interval masses from bounds on Stieltjes transforms

`mass_near_le` bounds interval mass using the imaginary transform at the interval scale.
`atom_eq_zero_of_im_le` excludes atoms where that imaginary part stays bounded.
`interval_mass_le` and `interval_mass_ge` convert square-root transform bounds
into bounds for interval masses; the final identities evaluate the square-root integrals.
-/

open MeasureTheory Filter Set Topology
open AnisotropicLocalLaws.StieltjesTransform (stieltjes)

namespace AnisotropicLocalLaws

variable (ν : Measure ℝ) [IsFiniteMeasure ν]

/-- **The local count**: `ν([x-r, x+r]) ≤ 2r Im S(x+ir)`. -/
theorem mass_near_le (x : ℝ) {r : ℝ} (hr : 0 < r) :
    ν.real (Icc (x - r) (x + r)) ≤ 2 * r * (stieltjes ν ((x : ℂ) + (r : ℂ) * Complex.I)).im := by
  have hre : ((x : ℂ) + (r : ℂ) * Complex.I).re = x := by simp
  have him : ((x : ℂ) + (r : ℂ) * Complex.I).im = r := by simp
  rw [stieltjes_im_eq ν (by rw [him]; exact hr), hre, him, ← integral_indicator_one measurableSet_Icc,
    ← mul_assoc, ← integral_const_mul]
  refine integral_mono ((integrable_const (1 : ℝ)).indicator measurableSet_Icc)
    ((integrable_sq_kernel ν x hr).const_mul _) fun t => ?_
  by_cases ht : t ∈ Icc (x - r) (x + r)
  · rw [indicator_of_mem ht, Pi.one_apply, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    nlinarith [ht.1, ht.2, mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)]
  · rw [indicator_of_notMem ht]
    positivity

/-- **No atom where `Im S` stays bounded.** -/
theorem atom_eq_zero_of_im_le {x C η₁ : ℝ} (hη₁ : 0 < η₁)
    (h : ∀ η : ℝ, 0 < η → η < η₁ → (stieltjes ν ((x : ℂ) + (η : ℂ) * Complex.I)).im ≤ C) :
    ν.real {x} = 0 := by
  refine le_antisymm ?_ measureReal_nonneg
  have hl : Tendsto (fun η : ℝ => 2 * η * C) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Continuous fun η : ℝ => 2 * η * C := by fun_prop
    have h2 := h1.tendsto 0
    simp only [mul_zero, zero_mul] at h2
    exact tendsto_nhdsWithin_of_tendsto_nhds h2
  refine ge_of_tendsto hl ?_
  filter_upwards [Ioo_mem_nhdsGT hη₁] with η hη
  have hη0 : 0 < η := hη.1
  have hx : x ∈ Icc (x - η) (x + η) := ⟨by linarith, by linarith⟩
  refine (measureReal_mono (singleton_subset_iff.mpr hx)).trans
    ((mass_near_le ν x hη0).trans ?_)
  exact mul_le_mul_of_nonneg_left (h η hη.1 hη.2) (by positivity)

theorem interval_mass_eq {a b : ℝ} (hab : a ≤ b) (ha : ν.real {a} = 0) (hb : ν.real {b} = 0) :
    ν.real (Ioo a b) + ν.real {a} / 2 + ν.real {b} / 2 = ν.real (Icc a b) := by
  rw [ha, hb, zero_div, add_zero, add_zero]
  refine le_antisymm (measureReal_mono Ioo_subset_Icc_self) ?_
  have h1 : Icc a b ⊆ Ioo a b ∪ ({a} ∪ {b}) := by
    intro t ht
    rcases ht.1.eq_or_lt with h | h
    · exact Or.inr (Or.inl h.symm)
    · rcases ht.2.eq_or_lt with h' | h'
      · exact Or.inr (Or.inr h')
      · exact Or.inl ⟨h, h'⟩
  have _ := hab
  calc ν.real (Icc a b) ≤ ν.real (Ioo a b ∪ ({a} ∪ {b})) := measureReal_mono h1
    _ ≤ ν.real (Ioo a b) + (ν.real {a} + ν.real {b}) :=
      (measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _))
    _ = ν.real (Ioo a b) := by rw [ha, hb]; ring

theorem intervalIntegrable_sqrt_abs (e a b : ℝ) :
    IntervalIntegrable (fun x : ℝ => √|x - e|) volume a b :=
  Continuous.intervalIntegrable (by fun_prop) a b

theorem intervalIntegrable_im (a b : ℝ) {η : ℝ} (hη : 0 < η) :
    IntervalIntegrable (fun x : ℝ => (stieltjes ν ((x : ℂ) + (η : ℂ) * Complex.I)).im) volume a b :=
  (Complex.continuous_im.comp (Density.continuous_stieltjes_line ν η hη)).intervalIntegrable
    a b

/-- **Upper bound of the mass of an interval**: if `Im S(x+iη) ≤ C√(|x-e|+η)` on `[a,b]` for small
`η`, then `π ν([a,b]) ≤ C ∫_a^b √|x-e| dx`. -/
theorem interval_mass_le {e a b C η₁ : ℝ} (hab : a ≤ b) (hη₁ : 0 < η₁) (hC : 0 ≤ C)
    (h : ∀ x ∈ Icc a b, ∀ η : ℝ, 0 < η → η < η₁ →
      (stieltjes ν ((x : ℂ) + (η : ℂ) * Complex.I)).im ≤ C * √(|x - e| + η)) :
    Real.pi * ν.real (Icc a b) ≤ C * ∫ x in a..b, √|x - e| := by
  have hat : ∀ x ∈ Icc a b, ν.real {x} = 0 := fun x hx =>
    atom_eq_zero_of_im_le ν (C := C * √(|x - e| + η₁)) hη₁ fun η h0 h1 =>
      (h x hx η h0 h1).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hC)
  rcases hab.eq_or_lt with rfl | hlt
  · rw [Icc_self, hat a ⟨le_rfl, le_rfl⟩, intervalIntegral.integral_same]; simp
  rw [← interval_mass_eq ν hab (hat a ⟨le_rfl, hab⟩) (hat b ⟨hab, le_rfl⟩)]
  have hl : Tendsto (fun η : ℝ => C * (∫ x in a..b, √|x - e|) + C * √η * (b - a)) (𝓝[>] 0)
      (𝓝 (C * ∫ x in a..b, √|x - e|)) := by
    have h1 : Continuous fun η : ℝ => C * (∫ x in a..b, √|x - e|) + C * √η * (b - a) := by
      fun_prop
    have h2 := h1.tendsto 0
    simp only [Real.sqrt_zero, mul_zero, zero_mul, add_zero] at h2
    exact tendsto_nhdsWithin_of_tendsto_nhds h2
  refine le_of_tendsto_of_tendsto (Density.tendsto_interval_im ν a b hlt) hl ?_
  filter_upwards [Ioo_mem_nhdsGT hη₁] with η hη
  have e1 : C * (∫ x in a..b, √|x - e|) + C * √η * (b - a) =
      ∫ x in a..b, (C * √|x - e| + C * √η) := by
    rw [intervalIntegral.integral_add ((intervalIntegrable_sqrt_abs e a b).const_mul C)
      intervalIntegrable_const, intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      smul_eq_mul]
    ring
  rw [e1]
  refine intervalIntegral.integral_mono_on hab (intervalIntegrable_im ν a b hη.1)
    (((intervalIntegrable_sqrt_abs e a b).const_mul C).add intervalIntegrable_const) fun x hx => ?_
  refine (h x hx η hη.1 hη.2).trans ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hC
  rw [Real.sqrt_le_left (by positivity), add_sq, Real.sq_sqrt (abs_nonneg _),
    Real.sq_sqrt hη.1.le]
  have : 0 ≤ 2 * √|x - e| * √η := by positivity
  linarith

/-- A lower bound `c √(|x - e| + η) ≤ Im S(x + iη)` on `[a, b]` at small
positive heights, with no atoms at the endpoints, gives
`c ∫_a^b √|x - e| dx ≤ π ν([a, b])`. -/
theorem interval_mass_ge {e a b c η₁ : ℝ} (hab : a ≤ b) (hη₁ : 0 < η₁) (hc : 0 ≤ c)
    (h : ∀ x ∈ Icc a b, ∀ η : ℝ, 0 < η → η < η₁ →
      c * √(|x - e| + η) ≤ (stieltjes ν ((x : ℂ) + (η : ℂ) * Complex.I)).im)
    (ha : ν.real {a} = 0) (hb : ν.real {b} = 0) :
    c * ∫ x in a..b, √|x - e| ≤ Real.pi * ν.real (Icc a b) := by
  rcases hab.eq_or_lt with rfl | hlt
  · rw [intervalIntegral.integral_same, mul_zero]
    exact mul_nonneg Real.pi_pos.le measureReal_nonneg
  rw [← interval_mass_eq ν hab ha hb]
  refine ge_of_tendsto (Density.tendsto_interval_im ν a b hlt) ?_
  filter_upwards [Ioo_mem_nhdsGT hη₁] with η hη
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hab ((intervalIntegrable_sqrt_abs e a b).const_mul c)
    (intervalIntegrable_im ν a b hη.1) fun x hx => ?_
  refine le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hc) (h x hx η hη.1 hη.2)
  linarith [hη.1]

/-- `∫_0^s √x dx = (2/3) s^{3/2}`. -/
theorem integral_sqrt_zero {s : ℝ} (hs : 0 ≤ s) :
    ∫ x in (0 : ℝ)..s, √|x| = 2 / 3 * s ^ (3 / 2 : ℝ) := by
  have h1 : ∫ x in (0 : ℝ)..s, √|x| = ∫ x in (0 : ℝ)..s, x ^ (1 / 2 : ℝ) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hs] at hx
    simp only [abs_of_nonneg hx.1, Real.sqrt_eq_rpow]
  rw [h1, integral_rpow (Or.inl (by norm_num)), show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num,
    Real.zero_rpow (by norm_num)]
  ring

/-- The integral on the left of a right edge. -/
theorem integral_sqrt_right {e x : ℝ} (hx : x ≤ e) :
    ∫ t in x..e, √|t - e| = 2 / 3 * (e - x) ^ (3 / 2 : ℝ) := by
  have h := intervalIntegral.integral_comp_sub_left (a := x) (b := e) (fun t : ℝ => √|t|) e
  rw [sub_self, integral_sqrt_zero (sub_nonneg.mpr hx)] at h
  rw [← h]
  exact intervalIntegral.integral_congr fun t _ => by simp only [abs_sub_comm]

/-- The integral on the right of a left edge. -/
theorem integral_sqrt_left {e x : ℝ} (hx : e ≤ x) :
    ∫ t in e..x, √|t - e| = 2 / 3 * (x - e) ^ (3 / 2 : ℝ) := by
  have h := intervalIntegral.integral_comp_sub_right (a := e) (b := x) (fun t : ℝ => √|t|) e
  rw [sub_self, integral_sqrt_zero (sub_nonneg.mpr hx)] at h
  exact h

/-- `(b-a)√s ≤ ∫_a^b √|x-e|` when `s ≤ |x-e|` on `[a,b]`. -/
theorem mul_sqrt_le_integral {e a b s : ℝ} (hab : a ≤ b) (h : ∀ x ∈ Icc a b, s ≤ |x - e|) :
    (b - a) * √s ≤ ∫ x in a..b, √|x - e| := by
  have h1 : ∫ _ in a..b, √s = (b - a) * √s := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  rw [← h1]
  exact intervalIntegral.integral_mono_on hab intervalIntegrable_const
    (intervalIntegrable_sqrt_abs e a b) fun x hx => Real.sqrt_le_sqrt (h x hx)

end AnisotropicLocalLaws
