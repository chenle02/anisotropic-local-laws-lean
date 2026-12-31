import AnisotropicLocalLaws.Examples.IidArray

/-! # Moments from polynomial tail bounds

`integrable_abs_pow_of_tail_one` and `integrable_abs_pow_of_tail` prove finiteness
of absolute integer moments below a polynomial tail exponent.
`cutMom_step` compares truncated moments at consecutive cutoffs.
`cutMom_growth` gives linear growth along geometric cutoffs under two-sided tail bounds.
-/

open MeasureTheory Filter Finset ProbabilityTheory
open scoped BigOperators

namespace AnisotropicLocalLaws

theorem measurableSet_abs_gt (T : ℝ) : MeasurableSet {x : ℝ | T < |x|} :=
  measurableSet_lt measurable_const continuous_abs.measurable

theorem measurableSet_abs_le (T : ℝ) : MeasurableSet {x : ℝ | |x| ≤ T} :=
  measurableSet_le continuous_abs.measurable measurable_const

theorem two_pow_rpow (j : ℕ) (e : ℝ) : ((2 : ℝ) ^ j) ^ e = ((2 : ℝ) ^ e) ^ j := by
  rw [← Real.rpow_natCast 2 j, ← Real.rpow_mul (show (0 : ℝ) ≤ 2 by norm_num), mul_comm,
    Real.rpow_mul (show (0 : ℝ) ≤ 2 by norm_num), Real.rpow_natCast]

/-! ### Finite moments from an upper bound of the tail -/

/-- The dyadic shell `{2^j < |x| ≤ 2^{j+1}}`. -/
def dyShell (j : ℕ) : Set ℝ := {x | 2 ^ j < |x| ∧ |x| ≤ 2 ^ (j + 1)}

theorem dyShell_cover : {x : ℝ | |x| ≤ 1} ∪ ⋃ j, dyShell j = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  by_cases h1 : |x| ≤ 1
  · exact Or.inl h1
  · refine Or.inr ?_
    have hex : ∃ j : ℕ, |x| ≤ 2 ^ j := by
      obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt |x| (one_lt_two : (1 : ℝ) < 2)
      exact ⟨j, hj.le⟩
    classical
    have hspec := Nat.find_spec hex
    have hpos : Nat.find hex ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at hspec
      exact h1 hspec
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos
    have hmin : ¬ |x| ≤ 2 ^ m := Nat.find_min hex (by rw [hm]; exact Nat.lt_succ_self m)
    rw [hm] at hspec
    exact Set.mem_iUnion.mpr ⟨m, not_le.mp hmin, hspec⟩

/-- If `P(|y| > s) ≤ C s^{-q}` for all `s ≥ 1`, then `E|y|^k < ∞` for every natural `k < q`. -/
theorem integrable_abs_pow_of_tail_one {ρ : Measure ℝ} [IsFiniteMeasure ρ] {C q : ℝ} {k : ℕ}
    (hkq : (k : ℝ) < q) (h : ∀ s : ℝ, 1 ≤ s → ρ.real {x | s < |x|} ≤ C * s ^ (-q)) :
    Integrable (fun x : ℝ => |x| ^ k) ρ := by
  have hm : Measurable fun x : ℝ => |x| ^ k := (continuous_abs.pow k).measurable
  have hbd : ∀ (s : Set ℝ) (T : ℝ), MeasurableSet s → (∀ x ∈ s, |x| ≤ T) →
      IntegrableOn (fun x : ℝ => |x| ^ k) s ρ := fun s T hs hT =>
    IntegrableOn.of_bound (measure_lt_top ρ s) hm.aestronglyMeasurable (T ^ k)
      (ae_restrict_of_forall_mem hs fun x hx => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (abs_nonneg x) (hT x hx) k)
  have hsm : ∀ j, MeasurableSet (dyShell j) := fun j =>
    (measurableSet_abs_gt (2 ^ j)).inter (measurableSet_abs_le (2 ^ (j + 1)))
  have h0 : IntegrableOn (fun x : ℝ => |x| ^ k) {x : ℝ | |x| ≤ 1} ρ :=
    hbd _ 1 (measurableSet_abs_le 1) fun x hx => hx
  have hi : ∀ j, IntegrableOn (fun x : ℝ => |x| ^ k) (dyShell j) ρ := fun j =>
    hbd _ (2 ^ (j + 1)) (hsm j) fun x hx => hx.2
  have hr0 : (0 : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) - q) := Real.rpow_nonneg (by norm_num) _
  have hr1 : (2 : ℝ) ^ ((k : ℝ) - q) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hsum : Summable fun j : ℕ => ∫ x in dyShell j, ‖|x| ^ k‖ ∂ρ := by
    refine Summable.of_nonneg_of_le (fun j => integral_nonneg fun x => norm_nonneg _) (fun j => ?_)
      ((summable_geometric_of_lt_one hr0 hr1).mul_left (2 ^ k * C))
    have hT : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have hT0 : (0 : ℝ) < 2 ^ j := by positivity
    have h1 : ∫ x in dyShell j, ‖|x| ^ k‖ ∂ρ ≤ (2 ^ (j + 1)) ^ k * ρ.real (dyShell j) := by
      have h1a := norm_setIntegral_le_of_norm_le_const (μ := ρ) (s := dyShell j)
        (f := fun x : ℝ => ‖|x| ^ k‖) (C := (2 ^ (j + 1)) ^ k) (measure_lt_top ρ _) fun x hx => by
          rw [norm_norm, Real.norm_of_nonneg (by positivity)]
          exact pow_le_pow_left₀ (abs_nonneg x) hx.2 k
      exact (Real.le_norm_self _).trans h1a
    have h2a : ρ.real (dyShell j) ≤ ρ.real {x : ℝ | 2 ^ j < |x|} :=
      measureReal_mono fun x hx => hx.1
    have h2 : ρ.real (dyShell j) ≤ C * (2 ^ j) ^ (-q) := h2a.trans (h _ hT)
    have e1 : ((2 : ℝ) ^ j) ^ k * ((2 : ℝ) ^ j) ^ (-q) = ((2 : ℝ) ^ ((k : ℝ) - q)) ^ j := by
      rw [← two_pow_rpow j ((k : ℝ) - q), ← Real.rpow_natCast ((2 : ℝ) ^ j) k,
        ← Real.rpow_add hT0, sub_eq_add_neg]
    have h3 : ((2 : ℝ) ^ (j + 1)) ^ k * (C * (2 ^ j) ^ (-q)) =
        2 ^ k * C * ((2 : ℝ) ^ ((k : ℝ) - q)) ^ j := by
      calc ((2 : ℝ) ^ (j + 1)) ^ k * (C * (2 ^ j) ^ (-q))
          = 2 ^ k * C * (((2 : ℝ) ^ j) ^ k * ((2 : ℝ) ^ j) ^ (-q)) := by ring
        _ = 2 ^ k * C * ((2 : ℝ) ^ ((k : ℝ) - q)) ^ j := by rw [e1]
    calc ∫ x in dyShell j, ‖|x| ^ k‖ ∂ρ ≤ (2 ^ (j + 1)) ^ k * ρ.real (dyShell j) := h1
      _ ≤ (2 ^ (j + 1)) ^ k * (C * (2 ^ j) ^ (-q)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 2 ^ k * C * ((2 : ℝ) ^ ((k : ℝ) - q)) ^ j := h3
  have hU := integrableOn_iUnion_of_summable_integral_norm hi hsum
  have hall := h0.union hU
  rwa [dyShell_cover, integrableOn_univ] at hall

/-- If `P(|y| > s) ≤ C s^{-q}` for all large `s`, then `E|y|^k < ∞` for every natural `k < q`. -/
theorem integrable_abs_pow_of_tail {ρ : Measure ℝ} [IsFiniteMeasure ρ] {C q : ℝ} {k : ℕ}
    (hkq : (k : ℝ) < q) (h : ∀ᶠ s : ℝ in atTop, ρ.real {x | s < |x|} ≤ C * s ^ (-q)) :
    Integrable (fun x : ℝ => |x| ^ k) ρ := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp h
  have hq : 0 < q := lt_of_le_of_lt (Nat.cast_nonneg k) hkq
  have hT1 : (1 : ℝ) ≤ max T 1 := le_max_right _ _
  have hT0 : (0 : ℝ) < max T 1 := by linarith
  have hm0 : 0 ≤ ρ.real Set.univ := measureReal_nonneg
  refine integrable_abs_pow_of_tail_one (C := |C| + ρ.real Set.univ * max T 1 ^ q) hkq
    fun s hs => ?_
  have hs0 : 0 < s := by linarith
  have hsq : 0 < s ^ (-q) := Real.rpow_pos_of_pos hs0 _
  have hadd : 0 ≤ ρ.real Set.univ * max T 1 ^ q :=
    mul_nonneg hm0 (Real.rpow_nonneg hT0.le _)
  rcases le_or_gt T s with hTs | hTs
  · calc ρ.real {x | s < |x|} ≤ C * s ^ (-q) := hT s hTs
      _ ≤ |C| * s ^ (-q) := mul_le_mul_of_nonneg_right (le_abs_self C) hsq.le
      _ ≤ (|C| + ρ.real Set.univ * max T 1 ^ q) * s ^ (-q) :=
          mul_le_mul_of_nonneg_right (by linarith) hsq.le
  · have h1 : ρ.real {x | s < |x|} ≤ ρ.real Set.univ := measureReal_mono (Set.subset_univ _)
    have h2 : 1 ≤ max T 1 ^ q * s ^ (-q) := by
      rw [Real.rpow_neg hs0.le, ← div_eq_mul_inv, ← Real.div_rpow hT0.le hs0.le]
      refine Real.one_le_rpow ?_ hq.le
      rw [le_div_iff₀ hs0]
      linarith [le_max_left T 1]
    have h3 : 0 ≤ |C| * s ^ (-q) := mul_nonneg (abs_nonneg C) hsq.le
    calc ρ.real {x | s < |x|} ≤ ρ.real Set.univ * 1 := by linarith
      _ ≤ ρ.real Set.univ * (max T 1 ^ q * s ^ (-q)) := mul_le_mul_of_nonneg_left h2 hm0
      _ ≤ (|C| + ρ.real Set.univ * max T 1 ^ q) * s ^ (-q) := by linarith

/-! ### Growth of truncated moments from a two-sided bound of the tail -/

/-- `∫ 1(|x| > T) dρ = ρ(|x| > T)`, with the indicator written as an `if`. -/
theorem integral_ite_tail (ρ : Measure ℝ) (T : ℝ) :
    ∫ x, (if |x| ≤ T then (0 : ℝ) else 1) ∂ρ = ρ.real {x | T < |x|} := by
  rw [← integral_indicator_one (measurableSet_abs_gt T)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases h : |x| ≤ T
  · simp [h, not_lt.mpr h]
  · simp [h, not_le.mp h]

theorem integrable_ite_tail (ρ : Measure ℝ) [IsFiniteMeasure ρ] (T : ℝ) :
    Integrable (fun x : ℝ => if |x| ≤ T then (0 : ℝ) else 1) ρ := by
  refine Integrable.of_bound
    (Measurable.ite (measurableSet_abs_le T) measurable_const measurable_const).aestronglyMeasurable
    1 (Eventually.of_forall fun x => ?_)
  show ‖(if |x| ≤ T then (0 : ℝ) else 1)‖ ≤ 1
  split_ifs <;> simp

/-- `|x|^ν 1(1 < |x| ≤ T)`. -/
noncomputable def cutMom (ν T x : ℝ) : ℝ := if 1 < |x| ∧ |x| ≤ T then |x| ^ ν else 0

theorem cutMom_nonneg (ν T x : ℝ) : 0 ≤ cutMom ν T x := by
  unfold cutMom; split_ifs
  · exact Real.rpow_nonneg (abs_nonneg x) _
  · exact le_rfl

theorem cutMom_measurable (ν T : ℝ) : Measurable (cutMom ν T) := by
  show Measurable fun x : ℝ => if 1 < |x| ∧ |x| ≤ T then |x| ^ ν else 0
  exact Measurable.ite ((measurableSet_abs_gt 1).inter (measurableSet_abs_le T))
    (continuous_abs.measurable.pow_const ν) measurable_const

theorem cutMom_le {ν T : ℝ} (hν : 0 ≤ ν) (hT : 0 ≤ T) (x : ℝ) : cutMom ν T x ≤ T ^ ν := by
  unfold cutMom; split_ifs with h
  · exact Real.rpow_le_rpow (abs_nonneg x) h.2 hν
  · exact Real.rpow_nonneg hT _

theorem cutMom_integrable (ρ : Measure ℝ) [IsFiniteMeasure ρ] {ν T : ℝ} (hν : 0 ≤ ν) (hT : 0 ≤ T) :
    Integrable (fun x => cutMom ν T x) ρ :=
  Integrable.of_bound (cutMom_measurable ν T).aestronglyMeasurable (T ^ ν)
    (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (cutMom_nonneg ν T x)]; exact cutMom_le hν hT x)

/-- One shell: `E[|y|^ν 1(1 < |y| ≤ MT)] ≥ E[|y|^ν 1(1 < |y| ≤ T)] + T^ν P(T < |y| ≤ MT)`. -/
theorem cutMom_step (ρ : Measure ℝ) [IsFiniteMeasure ρ] {ν T M : ℝ} (hν : 0 ≤ ν) (hT : 1 ≤ T)
    (hM : 1 ≤ M) :
    ∫ x, cutMom ν T x ∂ρ + T ^ ν * (ρ.real {x | T < |x|} - ρ.real {x | M * T < |x|}) ≤
      ∫ x, cutMom ν (M * T) x ∂ρ := by
  have hT0 : 0 ≤ T := by linarith
  have hTM : T ≤ M * T := by nlinarith
  have hi1 := integrable_ite_tail ρ T
  have hi2 := integrable_ite_tail ρ (M * T)
  have hd : Integrable (fun x : ℝ => (if |x| ≤ T then (0 : ℝ) else 1) -
      (if |x| ≤ M * T then (0 : ℝ) else 1)) ρ := hi1.sub hi2
  have hc : Integrable (fun x : ℝ => T ^ ν * ((if |x| ≤ T then (0 : ℝ) else 1) -
      (if |x| ≤ M * T then (0 : ℝ) else 1))) ρ := hd.const_mul _
  have hL : Integrable (fun x => cutMom ν T x + T ^ ν * ((if |x| ≤ T then (0 : ℝ) else 1) -
      (if |x| ≤ M * T then (0 : ℝ) else 1))) ρ :=
    (cutMom_integrable ρ hν hT0).add hc
  have key : ∫ x, (cutMom ν T x + T ^ ν * ((if |x| ≤ T then (0 : ℝ) else 1) -
      (if |x| ≤ M * T then (0 : ℝ) else 1))) ∂ρ ≤ ∫ x, cutMom ν (M * T) x ∂ρ := by
    refine integral_mono hL (cutMom_integrable ρ hν (hT0.trans hTM)) fun x => ?_
    have hmono : ¬ |x| ≤ T → T ^ ν ≤ |x| ^ ν := fun h =>
      Real.rpow_le_rpow hT0 (not_le.mp h).le hν
    have hTν : 0 ≤ T ^ ν := Real.rpow_nonneg hT0 _
    by_cases h1 : 1 < |x| <;> by_cases h2 : |x| ≤ T <;> by_cases h3 : |x| ≤ M * T <;>
      simp only [cutMom, h1, h2, h3, ↓reduceIte, and_self, and_true, and_false,
        sub_zero, sub_self, mul_zero, mul_one, add_zero, zero_add] <;>
      first | linarith | linarith [hmono h2]
  have e : ∫ x, (cutMom ν T x + T ^ ν * ((if |x| ≤ T then (0 : ℝ) else 1) -
      (if |x| ≤ M * T then (0 : ℝ) else 1))) ∂ρ =
      ∫ x, cutMom ν T x ∂ρ + T ^ ν * (ρ.real {x | T < |x|} - ρ.real {x | M * T < |x|}) := by
    rw [integral_add (cutMom_integrable ρ hν hT0) hc, integral_const_mul,
      integral_sub hi1 hi2, integral_ite_tail, integral_ite_tail]
  linarith

/-- If `c s^{-ν} ≤ P(|y| > s) ≤ C s^{-ν}` for `s ≥ 1` and `C M^{-ν} ≤ c/2`, then
`E[|y|^ν 1(1 < |y| ≤ M^J)] ≥ (c/2) J`. -/
theorem cutMom_growth (ρ : Measure ℝ) [IsFiniteMeasure ρ] {c C ν M : ℝ} (hν : 0 ≤ ν) (hM : 1 ≤ M)
    (hcM : C * M ^ (-ν) ≤ c / 2)
    (lower : ∀ s : ℝ, 1 ≤ s → c * s ^ (-ν) ≤ ρ.real {x | s < |x|})
    (upper : ∀ s : ℝ, 1 ≤ s → ρ.real {x | s < |x|} ≤ C * s ^ (-ν)) (J : ℕ) :
    c / 2 * J ≤ ∫ x, cutMom ν (M ^ J) x ∂ρ := by
  have hM0 : 0 < M := by linarith
  induction J with
  | zero =>
    rw [Nat.cast_zero, mul_zero]
    exact integral_nonneg fun x => cutMom_nonneg _ _ x
  | succ J ih =>
    have hT : 1 ≤ M ^ J := one_le_pow₀ hM
    have hT0 : 0 < M ^ J := by positivity
    have h1 := cutMom_step ρ hν hT hM
    have h2 := lower (M ^ J) hT
    have h3 := upper (M * M ^ J) (one_le_mul_of_one_le_of_one_le hM hT)
    have e1 : (M * M ^ J) ^ (-ν) = M ^ (-ν) * (M ^ J) ^ (-ν) :=
      Real.mul_rpow hM0.le hT0.le
    have e2 : (M ^ J) ^ ν * (M ^ J) ^ (-ν) = 1 := by
      rw [← Real.rpow_add hT0, add_neg_cancel, Real.rpow_zero]
    have hpos : 0 ≤ (M ^ J) ^ ν := Real.rpow_nonneg hT0.le _
    have h4 : c / 2 ≤
        (M ^ J) ^ ν * (ρ.real {x | M ^ J < |x|} - ρ.real {x | M * M ^ J < |x|}) := by
      have h5 : c * (M ^ J) ^ (-ν) - C * (M ^ (-ν) * (M ^ J) ^ (-ν)) ≤
          ρ.real {x | M ^ J < |x|} - ρ.real {x | M * M ^ J < |x|} := by
        rw [e1] at h3; linarith
      have h6 := mul_le_mul_of_nonneg_left h5 hpos
      have h7 : (M ^ J) ^ ν * (c * (M ^ J) ^ (-ν) - C * (M ^ (-ν) * (M ^ J) ^ (-ν))) =
          c - C * M ^ (-ν) := by
        calc (M ^ J) ^ ν * (c * (M ^ J) ^ (-ν) - C * (M ^ (-ν) * (M ^ J) ^ (-ν)))
            = ((M ^ J) ^ ν * (M ^ J) ^ (-ν)) * (c - C * M ^ (-ν)) := by ring
          _ = c - C * M ^ (-ν) := by rw [e2, one_mul]
      linarith
    rw [pow_succ']
    push_cast
    linarith

end AnisotropicLocalLaws
