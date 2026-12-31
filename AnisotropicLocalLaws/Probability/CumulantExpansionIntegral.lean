import AnisotropicLocalLaws.Probability.CumulantExpansionReal

/-! # Cumulant expansion with extended nonnegative bounds

`cumulant_expansion_ennreal` bounds the cumulant remainder using derivative suprema in `[0, ∞]`.
`cumulant_expansion_ennreal_integrable` gives integrability when this bound is finite.
`cumulant_expansion_of_finite` expresses the expansion with a bounded remainder.
`cumulant_expansion_ennreal_real` gives the estimate for real-valued functions.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

namespace AnisotropicLocalLaws

/-- The supremum of `|f^{(m)}|` over `[-s, s]`, taken in `[0, ∞]`, is finite for `f` of class
`C^m`. -/
theorem iSup_enorm_iteratedDeriv_lt_top {f : ℝ → ℂ} {m : ℕ}
    (hf : ContDiff ℝ (m : WithTop ℕ∞) f) (s : ℝ) :
    (⨆ (t : ℝ) (_ : |t| ≤ s), ‖iteratedDeriv m f t‖ₑ) < ⊤ := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -s) (b := s)).exists_bound_of_continuousOn
    (hf.continuous_iteratedDeriv' m).continuousOn
  refine lt_of_le_of_lt (iSup₂_le fun t ht => ?_) (ENNReal.ofReal_lt_top (r := B))
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hB t (abs_le.mp ht))

/-- The norm in `[0, ∞]` of a real number seen as a complex number. -/
theorem enorm_ofReal_complex (x : ℝ) : ‖(x : ℂ)‖ₑ = ‖x‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real]

section ENN
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- Either the tail contribution to the derivative-supremum bound is infinite,
or finite real derivative bounds reproduce the central supremum and the
tail-moment-weighted global supremum. -/
theorem cumulant_expansion_ennreal_cases {ξ : Ω → ℝ} (hm : AEStronglyMeasurable ξ μ) (l : ℕ)
    (hint : Integrable (fun ω => |ξ ω| ^ (l + 2)) μ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ((l + 1 : ℕ) : WithTop ℕ∞) f) {s : ℝ} (hs : 0 < s) :
    ENNReal.ofReal (PowerCounting.hkrConst l) *
        ENNReal.ofReal (∫ ω, {ω | s < |ξ ω|}.indicator (fun ω => |ξ ω| ^ (l + 2)) ω ∂μ) *
          (⨆ t : ℝ, ‖iteratedDeriv (l + 1) f t‖ₑ) = ⊤ ∨
      ∃ M1 M2 : ℝ, 0 ≤ M2 ∧ (∀ t, |t| ≤ s → ‖iteratedDeriv (l + 1) f t‖ ≤ M1) ∧
        (∀ᵐ ω ∂μ, s < |ξ ω| → ∀ t, |t| ≤ |ξ ω| → ‖iteratedDeriv (l + 1) f t‖ ≤ M2) ∧
        ENNReal.ofReal M1 = (⨆ (t : ℝ) (_ : |t| ≤ s), ‖iteratedDeriv (l + 1) f t‖ₑ) ∧
        ENNReal.ofReal (∫ ω, {ω | s < |ξ ω|}.indicator (fun ω => |ξ ω| ^ (l + 2)) ω ∂μ) *
            ENNReal.ofReal M2 =
          ENNReal.ofReal (∫ ω, {ω | s < |ξ ω|}.indicator (fun ω => |ξ ω| ^ (l + 2)) ω ∂μ) *
            ⨆ t : ℝ, ‖iteratedDeriv (l + 1) f t‖ₑ := by
  have hS1 : (⨆ (t : ℝ) (_ : |t| ≤ s), ‖iteratedDeriv (l + 1) f t‖ₑ) ≠ ⊤ :=
    (iSup_enorm_iteratedDeriv_lt_top hf s).ne
  have hM1 : ∀ t, |t| ≤ s → ‖iteratedDeriv (l + 1) f t‖ ≤
      (⨆ (t : ℝ) (_ : |t| ≤ s), ‖iteratedDeriv (l + 1) f t‖ₑ).toReal := fun t ht =>
    le_of_eq_of_le (toReal_enorm _).symm (ENNReal.toReal_mono hS1
      (le_iSup₂ (f := fun (t : ℝ) (_ : |t| ≤ s) => ‖iteratedDeriv (l + 1) f t‖ₑ) t ht))
  have hnn : ∀ ω, 0 ≤ {ω | s < |ξ ω|}.indicator (fun ω => |ξ ω| ^ (l + 2)) ω := fun ω =>
    Set.indicator_nonneg (fun ω _ => pow_nonneg (abs_nonneg (ξ ω)) (l + 2)) ω
  by_cases hT : ∫ ω, {ω | s < |ξ ω|}.indicator (fun ω => |ξ ω| ^ (l + 2)) ω ∂μ = 0
  · -- the tail moment is `0`: then `|ξ| ≤ s` almost surely
    have hi : Integrable (fun ω => {ω | s < |ξ ω|}.indicator (fun ω => |ξ ω| ^ (l + 2)) ω) μ :=
      (integrable_tailPow hm s hint).congr
        (Filter.Eventually.of_forall fun ω => (indicator_abs_pow ξ s (l + 2) ω).symm)
    have h0 := (integral_eq_zero_iff_of_nonneg hnn hi).mp hT
    refine Or.inr ⟨_, 0, le_rfl, hM1, ?_, ENNReal.ofReal_toReal hS1, ?_⟩
    · filter_upwards [h0] with ω hω hlt
      have h1 : tailPow s (l + 2) (ξ ω) = 0 := (indicator_abs_pow ξ s (l + 2) ω).symm.trans hω
      rw [tailPow_of_lt hlt] at h1
      exact absurd h1 (pow_pos (hs.trans hlt) (l + 2)).ne'
    · rw [hT, ENNReal.ofReal_zero, zero_mul, zero_mul]
  · by_cases hS : (⨆ t : ℝ, ‖iteratedDeriv (l + 1) f t‖ₑ) = ⊤
    · -- the tail moment is positive and the supremum over `ℝ` is `∞`
      left
      have hTpos : 0 < ∫ ω, {ω | s < |ξ ω|}.indicator (fun ω => |ξ ω| ^ (l + 2)) ω ∂μ :=
        lt_of_le_of_ne (integral_nonneg hnn) (Ne.symm hT)
      have hC : 0 < PowerCounting.hkrConst l := by
        unfold PowerCounting.hkrConst
        positivity
      rw [hS]
      exact ENNReal.mul_top
        (mul_ne_zero (ENNReal.ofReal_pos.mpr hC).ne' (ENNReal.ofReal_pos.mpr hTpos).ne')
    · -- `f^{(ℓ+1)}` is bounded on `ℝ`
      refine Or.inr ⟨_, (⨆ t : ℝ, ‖iteratedDeriv (l + 1) f t‖ₑ).toReal, ENNReal.toReal_nonneg,
        hM1, Filter.Eventually.of_forall fun ω _ t _ => ?_, ENNReal.ofReal_toReal hS1, ?_⟩
      · exact le_of_eq_of_le (toReal_enorm _).symm
          (ENNReal.toReal_mono hS (le_iSup (fun t : ℝ => ‖iteratedDeriv (l + 1) f t‖ₑ) t))
      · rw [ENNReal.ofReal_toReal hS]

/-- For a centered variable with finite absolute moment of order `l + 2` and
a function of class `C^(l + 1)`, the cumulant remainder is bounded in `[0, ∞]`
by the central moment and tail moment times the corresponding derivative suprema. -/
theorem cumulant_expansion_ennreal {ξ : Ω → ℝ} (hm : AEStronglyMeasurable ξ μ) (l : ℕ)
    (hint : Integrable (fun ω => |ξ ω| ^ (l + 2)) μ) (hmean : ∫ ω, ξ ω ∂μ = 0) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ((l + 1 : ℕ) : WithTop ℕ∞) f) {s : ℝ} (hs : 0 < s) :
    ENNReal.ofReal ‖(∫ ω, (ξ ω : ℂ) * f (ξ ω) ∂μ) - ∑ k ∈ Finset.Icc 1 l,
        kappa (k + 1) ξ μ / (k.factorial : ℂ) * ∫ ω, iteratedDeriv k f (ξ ω) ∂μ‖ ≤
      ENNReal.ofReal (PowerCounting.hkrConst l) * ENNReal.ofReal (∫ ω, |ξ ω| ^ (l + 2) ∂μ) *
          (⨆ (t : ℝ) (_ : |t| ≤ s), ‖iteratedDeriv (l + 1) f t‖ₑ) +
        ENNReal.ofReal (PowerCounting.hkrConst l) *
          ENNReal.ofReal (∫ ω, {ω | s < |ξ ω|}.indicator (fun ω => |ξ ω| ^ (l + 2)) ω ∂μ) *
            ⨆ t : ℝ, ‖iteratedDeriv (l + 1) f t‖ₑ := by
  rcases cumulant_expansion_ennreal_cases hm l hint hf hs with
    htop | ⟨M1, M2, hM2n, hM1, hM2, e1, e2⟩
  · exact le_top.trans ((le_of_eq htop.symm).trans le_add_self)
  · have hC : 0 ≤ PowerCounting.hkrConst l := PowerCounting.hkrConst_nonneg l
    have hA : 0 ≤ ∫ ω, |ξ ω| ^ (l + 2) ∂μ := integral_nonneg fun ω => pow_nonneg (abs_nonneg _) _
    have hT : 0 ≤ ∫ ω, {ω | s < |ξ ω|}.indicator (fun ω => |ξ ω| ^ (l + 2)) ω ∂μ :=
      integral_nonneg fun ω =>
        Set.indicator_nonneg (fun ω _ => pow_nonneg (abs_nonneg (ξ ω)) (l + 2)) ω
    have hM1n : 0 ≤ M1 := (norm_nonneg _).trans (hM1 0 (by rw [abs_zero]; exact hs.le))
    refine (ENNReal.ofReal_le_ofReal
      (cumulant_expansion_general hm l hint hmean hf hs.le hM1 hM2)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_add (mul_nonneg hA hM1n) (mul_nonneg hT hM2n),
      ENNReal.ofReal_mul hA, ENNReal.ofReal_mul hT, e1, e2, mul_add, mul_assoc, mul_assoc]

/-- For a variable with finite absolute moment of order `l + 2` and a function
of class `C^(l + 1)`, either the moment–supremum bound is infinite, or
`ξ f(ξ)` and every derivative term through order `l` are integrable. -/
theorem cumulant_expansion_ennreal_integrable {ξ : Ω → ℝ} (hm : AEStronglyMeasurable ξ μ)
    (l : ℕ) (hint : Integrable (fun ω => |ξ ω| ^ (l + 2)) μ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ((l + 1 : ℕ) : WithTop ℕ∞) f) {s : ℝ} (hs : 0 < s) :
    ENNReal.ofReal (PowerCounting.hkrConst l) * ENNReal.ofReal (∫ ω, |ξ ω| ^ (l + 2) ∂μ) *
          (⨆ (t : ℝ) (_ : |t| ≤ s), ‖iteratedDeriv (l + 1) f t‖ₑ) +
        ENNReal.ofReal (PowerCounting.hkrConst l) *
          ENNReal.ofReal (∫ ω, {ω | s < |ξ ω|}.indicator (fun ω => |ξ ω| ^ (l + 2)) ω ∂μ) *
            (⨆ t : ℝ, ‖iteratedDeriv (l + 1) f t‖ₑ) = ⊤ ∨
      (Integrable (fun ω => (ξ ω : ℂ) * f (ξ ω)) μ ∧
        ∀ k, k ≤ l → Integrable (fun ω => iteratedDeriv k f (ξ ω)) μ) := by
  rcases cumulant_expansion_ennreal_cases hm l hint hf hs with
    htop | ⟨M1, M2, -, hM1, hM2, -, -⟩
  · exact Or.inl (ENNReal.add_eq_top.mpr (Or.inr htop))
  · have h := cumulant_expansion_integrable hm l hint hf hs.le hM1 hM2
    exact Or.inr ⟨h.1, h.2.1⟩

/-- For a real function of class `C^(l + 1)`, complexification carries the
real cumulant-expansion difference to the complex cumulant-expansion difference. -/
theorem cumulant_expansion_ofReal_eq {ξ : Ω → ℝ} (hm : AEStronglyMeasurable ξ μ) (l : ℕ)
    (hint : Integrable (fun ω => |ξ ω| ^ (l + 2)) μ) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ((l + 1 : ℕ) : WithTop ℕ∞) g) :
    (∫ ω, (ξ ω : ℂ) * ((g (ξ ω) : ℝ) : ℂ) ∂μ) - ∑ k ∈ Finset.Icc 1 l,
        kappa (k + 1) ξ μ / (k.factorial : ℂ) *
          ∫ ω, iteratedDeriv k (fun t => (g t : ℂ)) (ξ ω) ∂μ =
      (((∫ ω, ξ ω * g (ξ ω) ∂μ) - ∑ k ∈ Finset.Icc 1 l,
        (kappa (k + 1) ξ μ).re / (k.factorial : ℝ) *
          ∫ ω, iteratedDeriv k g (ξ ω) ∂μ : ℝ) : ℂ) := by
  have hD : ∀ k, k ≤ l + 1 →
      iteratedDeriv k (fun t => (g t : ℂ)) = fun t => ((iteratedDeriv k g t : ℝ) : ℂ) :=
    fun k hk => iteratedDeriv_ofReal_comp k g (hg.of_le (by exact_mod_cast hk))
  rw [Complex.ofReal_sub, Complex.ofReal_sum, ← integral_complex_ofReal]
  congr 1
  · refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    exact (Complex.ofReal_mul _ _).symm
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_Icc.mp hk
    have hre : kappa (k + 1) ξ μ = (((kappa (k + 1) ξ μ).re : ℝ) : ℂ) :=
      Complex.ext (Complex.ofReal_re _).symm (by
        rw [Complex.ofReal_im]
        exact kappa_im hm (integrable_abs_pow_of_le hm (by omega) hint))
    rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast, ← hre,
      ← integral_complex_ofReal, hD k (by omega)]

/-- For a centered variable and a real function of class `C^(l + 1)`,
the real cumulant remainder obeys the extended nonnegative moment–supremum bound. -/
theorem cumulant_expansion_ennreal_real {ξ : Ω → ℝ} (hm : AEStronglyMeasurable ξ μ) (l : ℕ)
    (hint : Integrable (fun ω => |ξ ω| ^ (l + 2)) μ) (hmean : ∫ ω, ξ ω ∂μ = 0) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ((l + 1 : ℕ) : WithTop ℕ∞) g) {s : ℝ} (hs : 0 < s) :
    ENNReal.ofReal |(∫ ω, ξ ω * g (ξ ω) ∂μ) - ∑ k ∈ Finset.Icc 1 l,
        (kappa (k + 1) ξ μ).re / (k.factorial : ℝ) * ∫ ω, iteratedDeriv k g (ξ ω) ∂μ| ≤
      ENNReal.ofReal (PowerCounting.hkrConst l) * ENNReal.ofReal (∫ ω, |ξ ω| ^ (l + 2) ∂μ) *
          (⨆ (t : ℝ) (_ : |t| ≤ s), ‖iteratedDeriv (l + 1) g t‖ₑ) +
        ENNReal.ofReal (PowerCounting.hkrConst l) *
          ENNReal.ofReal (∫ ω, {ω | s < |ξ ω|}.indicator (fun ω => |ξ ω| ^ (l + 2)) ω ∂μ) *
            ⨆ t : ℝ, ‖iteratedDeriv (l + 1) g t‖ₑ := by
  have h := cumulant_expansion_ennreal hm l hint hmean (f := fun t => (g t : ℂ))
    (Complex.ofRealCLM.contDiff.comp hg) hs
  rw [cumulant_expansion_ofReal_eq hm l hint hg, Complex.norm_real, Real.norm_eq_abs,
    iteratedDeriv_ofReal_comp (l + 1) g hg] at h
  simp only [enorm_ofReal_complex] at h
  exact h

/-- When the moment–supremum bound is finite, all terms are integrable and
the cumulant expansion has a complex remainder whose norm is at most that bound. -/
theorem cumulant_expansion_of_finite {ξ : Ω → ℝ} (hm : AEStronglyMeasurable ξ μ) (l : ℕ)
    (hint : Integrable (fun ω => |ξ ω| ^ (l + 2)) μ) (hmean : ∫ ω, ξ ω ∂μ = 0) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ((l + 1 : ℕ) : WithTop ℕ∞) f) {s : ℝ} (hs : 0 < s)
    (hfin :
      ENNReal.ofReal (PowerCounting.hkrConst l) * ENNReal.ofReal (∫ ω, |ξ ω| ^ (l + 2) ∂μ) *
          (⨆ (t : ℝ) (_ : |t| ≤ s), ‖iteratedDeriv (l + 1) f t‖ₑ) +
        ENNReal.ofReal (PowerCounting.hkrConst l) *
          ENNReal.ofReal (∫ ω, {ω | s < |ξ ω|}.indicator (fun ω => |ξ ω| ^ (l + 2)) ω ∂μ) *
            ⨆ t : ℝ, ‖iteratedDeriv (l + 1) f t‖ₑ ≠ ⊤) :
    Integrable (fun ω => (ξ ω : ℂ) * f (ξ ω)) μ ∧
    (∀ k, k ≤ l → Integrable (fun ω => iteratedDeriv k f (ξ ω)) μ) ∧
    ∃ R : ℂ, (∫ ω, (ξ ω : ℂ) * f (ξ ω) ∂μ) = (∑ k ∈ Finset.Icc 1 l,
        kappa (k + 1) ξ μ / (k.factorial : ℂ) * ∫ ω, iteratedDeriv k f (ξ ω) ∂μ) + R ∧
      ENNReal.ofReal ‖R‖ ≤
      ENNReal.ofReal (PowerCounting.hkrConst l) * ENNReal.ofReal (∫ ω, |ξ ω| ^ (l + 2) ∂μ) *
          (⨆ (t : ℝ) (_ : |t| ≤ s), ‖iteratedDeriv (l + 1) f t‖ₑ) +
        ENNReal.ofReal (PowerCounting.hkrConst l) *
          ENNReal.ofReal (∫ ω, {ω | s < |ξ ω|}.indicator (fun ω => |ξ ω| ^ (l + 2)) ω ∂μ) *
            ⨆ t : ℝ, ‖iteratedDeriv (l + 1) f t‖ₑ := by
  rcases cumulant_expansion_ennreal_integrable hm l hint hf hs with h | h
  · exact absurd h hfin
  · exact ⟨h.1, h.2, _, (add_sub_cancel _ _).symm,
      cumulant_expansion_ennreal hm l hint hmean hf hs⟩

/-- When the moment–supremum bound is finite, all terms of the real cumulant
expansion are integrable and the real remainder has absolute value at most that bound. -/
theorem cumulant_expansion_of_finite_real {ξ : Ω → ℝ} (hm : AEStronglyMeasurable ξ μ) (l : ℕ)
    (hint : Integrable (fun ω => |ξ ω| ^ (l + 2)) μ) (hmean : ∫ ω, ξ ω ∂μ = 0) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ((l + 1 : ℕ) : WithTop ℕ∞) g) {s : ℝ} (hs : 0 < s)
    (hfin :
      ENNReal.ofReal (PowerCounting.hkrConst l) * ENNReal.ofReal (∫ ω, |ξ ω| ^ (l + 2) ∂μ) *
          (⨆ (t : ℝ) (_ : |t| ≤ s), ‖iteratedDeriv (l + 1) g t‖ₑ) +
        ENNReal.ofReal (PowerCounting.hkrConst l) *
          ENNReal.ofReal (∫ ω, {ω | s < |ξ ω|}.indicator (fun ω => |ξ ω| ^ (l + 2)) ω ∂μ) *
            ⨆ t : ℝ, ‖iteratedDeriv (l + 1) g t‖ₑ ≠ ⊤) :
    Integrable (fun ω => ξ ω * g (ξ ω)) μ ∧
    (∀ k, k ≤ l → Integrable (fun ω => iteratedDeriv k g (ξ ω)) μ) ∧
    ∃ R : ℝ, (∫ ω, ξ ω * g (ξ ω) ∂μ) = (∑ k ∈ Finset.Icc 1 l,
        (kappa (k + 1) ξ μ).re / (k.factorial : ℝ) * ∫ ω, iteratedDeriv k g (ξ ω) ∂μ) + R ∧
      ENNReal.ofReal |R| ≤
      ENNReal.ofReal (PowerCounting.hkrConst l) * ENNReal.ofReal (∫ ω, |ξ ω| ^ (l + 2) ∂μ) *
          (⨆ (t : ℝ) (_ : |t| ≤ s), ‖iteratedDeriv (l + 1) g t‖ₑ) +
        ENNReal.ofReal (PowerCounting.hkrConst l) *
          ENNReal.ofReal (∫ ω, {ω | s < |ξ ω|}.indicator (fun ω => |ξ ω| ^ (l + 2)) ω ∂μ) *
            ⨆ t : ℝ, ‖iteratedDeriv (l + 1) g t‖ₑ := by
  have h := cumulant_expansion_ennreal_integrable hm l hint (f := fun t => (g t : ℂ))
    (Complex.ofRealCLM.contDiff.comp hg) hs
  rw [iteratedDeriv_ofReal_comp (l + 1) g hg] at h
  simp only [enorm_ofReal_complex] at h
  rcases h with h | ⟨h1, h2⟩
  · exact absurd h hfin
  · refine ⟨?_, fun k hk => ?_, _, (add_sub_cancel _ _).symm,
      cumulant_expansion_ennreal_real hm l hint hmean hg hs⟩
    · have h3 := h1.re
      simpa using h3
    · have h3 := (h2 k hk).re
      rw [iteratedDeriv_ofReal_comp k g (hg.of_le (by exact_mod_cast (by omega : k ≤ l + 1)))] at h3
      simpa using h3

end ENN

end AnisotropicLocalLaws
