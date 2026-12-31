import AnisotropicLocalLaws.Truncation.Entry

/-! # Matrix truncation with moment and tail control

`IidEntries` records independent identically distributed centered entries with variance 1/n
and a fourth moment bound. `EntryTailControl` gives stochastic control of the maximum entry.
`as_support_i` proves moment and support bounds for the normalized truncation.
`as_support_ii` makes its norm difference from the original matrix smaller than
any prescribed inverse power of n with high probability.
-/

open MeasureTheory Filter Finset ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section OneSize
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Independent identically distributed centered entries with variance 1/n,
integrable fourth powers, and fourth moments at most `C4/n²`. -/
structure IidEntries (P : Measure Ω) (n p : ℕ) (Z : Ω → Matrix (Fin n) (Fin p) ℝ) (C4 : ℝ) : Prop where
  entry : ∀ a b, NormalizedEntry P (fun ω => Z ω a b) n C4
  indep : iIndepFun (fun (q : Fin n × Fin p) ω => Z ω q.1 q.2) P
  ident : ∀ q q' : Fin n × Fin p,
    IdentDistrib (fun ω => Z ω q.1 q.2) (fun ω => Z ω q'.1 q'.2) P P

/-- `max_{i,j} |M_ij|` (zero for an empty matrix). -/
noncomputable def maxE {n p : ℕ} (M : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  ⨆ q : Fin n × Fin p, |M q.1 q.2|

theorem abs_le_maxE {n p : ℕ} (M : Matrix (Fin n) (Fin p) ℝ) (a : Fin n) (b : Fin p) :
    |M a b| ≤ maxE M :=
  le_ciSup (f := fun q : Fin n × Fin p => |M q.1 q.2|) (Set.finite_range _).bddAbove (a, b)

/-- `‖M‖ ≤ n p c` if the entries are at most `c`. -/
theorem norm_le_card_mul {n p : ℕ} (M : Matrix (Fin n) (Fin p) ℝ) {c : ℝ} (hc : 0 < c)
    (hM : ∀ a b, |M a b| ≤ c) : ‖M.map Complex.ofReal‖ ≤ n * p * c := by
  have h := norm_le_card (c⁻¹ • M) fun a b => by
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hc),
      inv_mul_le_iff₀ hc, mul_one]
    exact hM a b
  have e : M.map Complex.ofReal = (c : ℂ) • (c⁻¹ • M).map Complex.ofReal := by
    ext a b
    have : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    simp [this]
  rw [e, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hc.le
  simpa using h

variable {P : Measure Ω} [IsProbabilityMeasure P] {n p : ℕ} {Z : Ω → Matrix (Fin n) (Fin p) ℝ}
  {C4 t : ℝ}

/-- The matrix obtained by truncating, centering, and normalizing each entry at level t. -/
noncomputable def truncM (P : Measure Ω) (Z : Ω → Matrix (Fin n) (Fin p) ℝ) (t : ℝ) (ω : Ω) :
    Matrix (Fin n) (Fin p) ℝ :=
  Matrix.of fun a b => truncE P (fun ω => Z ω a b) n t ω

/-- If every tail probability δ satisfies `√(C4 δ) + δ ≤ 1/4`, the truncated matrix
has the entry moment assumptions with constant 16 C4 and entries bounded by 3t. -/
theorem truncM_C1 (H : IidEntries P n p Z C4) (ht : 0 ≤ t)
    (hδ : ∀ a b, √(C4 * P.real {ω | t < |Z ω a b|}) + P.real {ω | t < |Z ω a b|} ≤ 1 / 4) :
    IidEntries P n p (truncM P Z t) (16 * C4) ∧ ∀ ω a b, |truncM P Z t ω a b| ≤ 3 * t := by
  have hl : ∀ a b, _ := fun a b =>
    truncE_law (H.entry a b) (Nat.one_le_iff_ne_zero.mpr (by have := a.2; omega)) ht (hδ a b)
  refine ⟨⟨fun a b => (hl a b).1, ?_, fun q q' => ?_⟩, fun ω a b => (hl a b).2 ω⟩
  · exact H.indep.comp (fun q x => (cutE t x - meanE P (fun ω => Z ω q.1 q.2) t) /
      sdE P (fun ω => Z ω q.1 q.2) n t) fun q => ((cutE_measurable t).sub_const _).div_const _
  · have hc := (H.ident q q').comp (cutE_measurable t)
    have hm : meanE P (fun ω => Z ω q.1 q.2) t = meanE P (fun ω => Z ω q'.1 q'.2) t :=
      hc.integral_eq
    have hv : sdE P (fun ω => Z ω q.1 q.2) n t = sdE P (fun ω => Z ω q'.1 q'.2) n t := by
      unfold sdE
      rw [show variance (fun ω => cutE t (Z ω q.1 q.2)) P =
        variance (fun ω => cutE t (Z ω q'.1 q'.2)) P from hc.variance_eq]
    have h := (H.ident q q').comp (u := fun x => (cutE t x - meanE P (fun ω => Z ω q.1 q.2) t) /
      sdE P (fun ω => Z ω q.1 q.2) n t) (((cutE_measurable t).sub_const _).div_const _)
    have e : (fun ω => truncM P Z t ω q'.1 q'.2) = (fun x => (cutE t x -
        meanE P (fun ω => Z ω q.1 q.2) t) / sdE P (fun ω => Z ω q.1 q.2) n t) ∘
          fun ω => Z ω q'.1 q'.2 := by
      funext ω
      simp only [truncM, truncE, Matrix.of_apply, Function.comp_apply, hm, hv]
    rw [e]
    exact h

/-- If no entry is cut, each tail expression and truncated mean is at most e,
and `e ≤ 1/4`, then each entry changes by at most `e(3t + 1)`. -/
theorem truncM_close (H : IidEntries P n p Z C4) (ht : 0 ≤ t) {e : ℝ} (he : e ≤ 1 / 4)
    (hδ : ∀ a b, √(C4 * P.real {ω | t < |Z ω a b|}) + P.real {ω | t < |Z ω a b|} ≤ e)
    {ω : Ω} (hω : maxE (Z ω) ≤ t) (a : Fin n) (b : Fin p) (hm : |meanE P (fun ω => Z ω a b) t| ≤ e) :
    |(Z ω - truncM P Z t ω) a b| ≤ e * (3 * t + 1) := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by have := a.2; omega)
  have hb := (truncM_C1 H ht fun a b => (hδ a b).trans he).2 ω a b
  have hs := (abs_sdE_sub_one_le (t := t) (H.entry a b) hn ht).trans (hδ a b)
  have hz : cutE t (Z ω a b) = Z ω a b := ite_eq_left ((abs_le_maxE _ a b).trans hω)
  have hs0 : sdE P (fun ω => Z ω a b) n t ≠ 0 := by
    intro h0; rw [h0] at hs; norm_num at hs; linarith
  have e1 : (Z ω - truncM P Z t ω) a b = (sdE P (fun ω => Z ω a b) n t - 1) *
      truncM P Z t ω a b + meanE P (fun ω => Z ω a b) t := by
    simp only [Matrix.sub_apply, truncM, Matrix.of_apply, truncE, hz]
    field_simp
    ring
  rw [e1]
  have h3 : |(sdE P (fun ω => Z ω a b) n t - 1) * truncM P Z t ω a b| ≤ e * (3 * t) := by
    rw [abs_mul]
    exact mul_le_mul hs hb (abs_nonneg _) ((abs_nonneg _).trans hs)
  linarith [abs_add_le ((sdE P (fun ω => Z ω a b) n t - 1) * truncM P Z t ω a b)
    (meanE P (fun ω => Z ω a b) t)]

end OneSize

section Rand
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- A positive tail exponent, deterministic bounds `n^(-1/2) ≤ χ ≤ n^(-cχ)`, and
stochastic domination of the maximum entry by χ. -/
structure EntryTailControl (μ : ∀ n, Measure (Ω n)) (p : ℕ → ℕ)
    (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ) (χ : ℕ → ℝ) (cχ : ℝ) : Prop where
  c_pos : 0 < cχ
  low : ∀ n : ℕ, (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ χ n
  high : ∀ n : ℕ, χ n ≤ (n : ℝ) ^ (-cχ)
  supp : SDom μ (U := fun _ => Unit) (fun n _ ω => maxE (Z n ω)) (fun n _ _ => χ n)

/-- The normalized matrix truncation at level `n^ε χ`. -/
noncomputable def truncZ (μ : ∀ n, Measure (Ω n)) {p : ℕ → ℕ}
    (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ) (χ : ℕ → ℝ) (ε : ℝ) (n : ℕ) (ω : Ω n) :
    Matrix (Fin n) (Fin (p n)) ℝ :=
  truncM (μ n) (Z n) ((n : ℝ) ^ ε * χ n) ω

variable {μ : ∀ n, Measure (Ω n)} {p : ℕ → ℕ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χ : ℕ → ℝ} {C4 cχ ε : ℝ}

theorem EntryTailControl.χ_nonneg (S : EntryTailControl μ p Z χ cχ) (n : ℕ) : 0 ≤ χ n :=
  (Real.rpow_nonneg (Nat.cast_nonneg n) _).trans (S.low n)

theorem EntryTailControl.level_nonneg (S : EntryTailControl μ p Z χ cχ) (ε : ℝ) (n : ℕ) : 0 ≤ (n : ℝ) ^ ε * χ n :=
  mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (S.χ_nonneg n)

/-- `n^{-1/2} ≤ 3χ_ε ≤ n^{-c_χ/2}` for large `n`, if `0 < ε < c_χ/2`. -/
theorem EntryTailControl.level_bounds (S : EntryTailControl μ p Z χ cχ) (hε : 0 < ε) (hε2 : ε < cχ / 2) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 * ((n : ℝ) ^ ε * χ n) ∧
      3 * ((n : ℝ) ^ ε * χ n) ≤ (n : ℝ) ^ (-(cχ / 2)) := by
  filter_upwards [eventually_one_le_natCast, eventually_le_rpow 3 (sub_pos.mpr hε2)] with n hn h3
  have h0 : (0 : ℝ) < n := by linarith
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ ε := Real.one_le_rpow hn hε.le
  have hχ := S.χ_nonneg n
  refine ⟨(S.low n).trans (by nlinarith), ?_⟩
  calc 3 * ((n : ℝ) ^ ε * χ n)
      ≤ (n : ℝ) ^ (cχ / 2 - ε) * ((n : ℝ) ^ ε * (n : ℝ) ^ (-cχ)) := by
        gcongr
        exact S.high n
    _ = (n : ℝ) ^ (-(cχ / 2)) := by
        rw [← Real.rpow_add h0, ← Real.rpow_add h0]; congr 1; ring

variable [∀ n, IsProbabilityMeasure (μ n)]

/-- The entry tail assumption bounds the probability that either the maximum or
any individual entry exceeds `n^ε χ` by any fixed inverse power of n, eventually. -/
theorem EntryTailControl.tail (S : EntryTailControl μ p Z χ cχ) (hε : 0 < ε) {D : ℝ} (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, (μ n).real {ω | (n : ℝ) ^ ε * χ n < maxE (Z n ω)} ≤ (n : ℝ) ^ (-D) ∧
      ∀ a b, (μ n).real {ω | (n : ℝ) ^ ε * χ n < |Z n ω a b|} ≤ (n : ℝ) ^ (-D) := by
  filter_upwards [S.supp ε hε D hD] with n hn
  exact ⟨hn (), fun a b => (measureReal_mono fun ω hω =>
    lt_of_lt_of_le hω (abs_le_maxE (Z n ω) a b)).trans (hn ())⟩

/-- For every E > 0, the tail expression `√(C4 δ) + δ` and √n times the truncated
entry mean are at most n⁻ᴱ, uniformly over entries at sufficiently large sizes. -/
theorem trunc_small (H : ∀ n, IidEntries (μ n) n (p n) (Z n) C4) (S : EntryTailControl μ p Z χ cχ) (hε : 0 < ε)
    {E : ℝ} (hE : 0 < E) : ∀ᶠ n : ℕ in atTop, ∀ a b,
      √(C4 * (μ n).real {ω | (n : ℝ) ^ ε * χ n < |Z n ω a b|}) +
          (μ n).real {ω | (n : ℝ) ^ ε * χ n < |Z n ω a b|} ≤ (n : ℝ) ^ (-E) ∧
        √n * |meanE (μ n) (fun ω => Z n ω a b) ((n : ℝ) ^ ε * χ n)| ≤ (n : ℝ) ^ (-E) := by
  filter_upwards [S.tail hε (D := 2 * (E + 1)) (by linarith), eventually_one_le_natCast,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (√C4 + 1)] with n h1 hn hC a b
  have h0 : (0 : ℝ) < n := by linarith
  have hn1 : 1 ≤ n := by exact_mod_cast hn
  have hE4 := (H n).entry a b
  have hC4 := hE4.one_le hn1
  set δ := (μ n).real {ω | (n : ℝ) ^ ε * χ n < |Z n ω a b|}
  have hδ : δ ≤ (n : ℝ) ^ (-(2 * (E + 1))) := h1.2 a b
  set r := (n : ℝ) ^ (-(E + 1)) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos h0 _
  have hr1 : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith)
  have hr2 : (n : ℝ) ^ (-(2 * (E + 1))) = r ^ 2 := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul h0.le]; congr 1; push_cast; ring
  rw [hr2] at hδ
  have hrE : r * n = (n : ℝ) ^ (-E) := by
    rw [hr, ← Real.rpow_add_one h0.ne']; congr 1; ring
  have hrr : r ^ 2 ≤ r := by nlinarith
  constructor
  · have k1 : √(C4 * δ) ≤ √C4 * r := by
      rw [Real.sqrt_mul (by linarith)]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨hr0.le, hδ⟩) (Real.sqrt_nonneg _)
    calc √(C4 * δ) + δ ≤ r * (√C4 + 1) := by linarith
      _ ≤ r * n := mul_le_mul_of_nonneg_left hC hr0.le
      _ = _ := hrE
  · have k1 := meanE_sq_le (t := (n : ℝ) ^ ε * χ n) hE4
    have k2 : (√n * |meanE (μ n) (fun ω => Z n ω a b) ((n : ℝ) ^ ε * χ n)|) ^ 2 ≤ r ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h0.le, sq_abs]
      calc (n : ℝ) * meanE (μ n) (fun ω => Z n ω a b) ((n : ℝ) ^ ε * χ n) ^ 2
          ≤ n * ((n : ℝ)⁻¹ * δ) := mul_le_mul_of_nonneg_left k1 h0.le
        _ = δ := by field_simp
        _ ≤ _ := hδ
    refine ((le_abs_self _).trans (abs_le_of_sq_le_sq k2 hr0.le)).trans ?_
    rw [← hrE]
    nlinarith

/-- Eventually the truncation satisfies the entry moment assumptions with constant
16 C4, has entries bounded everywhere by `3n^ε χ`, and obeys the stated power bounds
on this support level when `0 < ε < cχ/2`. -/
theorem as_support_i (H : ∀ n, IidEntries (μ n) n (p n) (Z n) C4) (S : EntryTailControl μ p Z χ cχ) (hε : 0 < ε)
    (hε2 : ε < cχ / 2) : ∀ᶠ n : ℕ in atTop,
      IidEntries (μ n) n (p n) (truncZ μ Z χ ε n) (16 * C4) ∧
        (∀ ω a b, |truncZ μ Z χ ε n ω a b| ≤ 3 * ((n : ℝ) ^ ε * χ n)) ∧
        (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 * ((n : ℝ) ^ ε * χ n) ∧
        3 * ((n : ℝ) ^ ε * χ n) ≤ (n : ℝ) ^ (-(cχ / 2)) := by
  filter_upwards [trunc_small H S hε one_pos, S.level_bounds hε hε2,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (4 : ℝ)] with n h1 h2 h4
  have hq : (n : ℝ) ^ (-1 : ℝ) ≤ 1 / 4 := by
    rw [Real.rpow_neg_one, one_div]; exact inv_anti₀ (by norm_num) h4
  have h := truncM_C1 (H n) (S.level_nonneg ε n) fun a b => (h1 a b).1.trans hq
  exact ⟨h.1, h.2, h2⟩

/-- Entry moments and tails and an upper aspect ratio bound imply that truncation
changes the matrix norm by at most n⁻ᴰ¹ with failure probability at most n⁻ᴰ², eventually. -/
theorem as_support_ii (H : ∀ n, IidEntries (μ n) n (p n) (Z n) C4) (S : EntryTailControl μ p Z χ cχ) (hε : 0 < ε)
    (hε2 : ε < cχ / 2) {K : ℝ} (hp : ∀ n : ℕ, (p n : ℝ) ≤ K * n) {D₁ D₂ : ℝ} (hD₁ : 0 < D₁)
    (hD₂ : 0 < D₂) : ∀ᶠ n : ℕ in atTop,
      (μ n).real {ω | (n : ℝ) ^ (-D₁) < ‖(Z n ω - truncZ μ Z χ ε n ω).map Complex.ofReal‖} ≤
        (n : ℝ) ^ (-D₂) := by
  filter_upwards [trunc_small H S hε (E := D₁ + 3) (by linarith), S.level_bounds hε hε2,
    S.tail hε hD₂, tendsto_natCast_atTop_atTop.eventually_ge_atTop (4 : ℝ),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * K)] with n h1 h2 h3 h4 hK
  refine (measureReal_mono fun ω hω => ?_).trans h3.1
  by_contra hc
  have hc' : maxE (Z n ω) ≤ (n : ℝ) ^ ε * χ n := not_lt.mp hc
  have h0 : (0 : ℝ) < n := by linarith
  have hn1 : (1 : ℝ) ≤ n := by linarith
  set e := (n : ℝ) ^ (-(D₁ + 3)) with he
  have he0 : 0 < e := Real.rpow_pos_of_pos h0 _
  have heq : e * (n * n * n) = (n : ℝ) ^ (-D₁) := by
    have : (n : ℝ) ^ (-D₁) = (n : ℝ) ^ (-(D₁ + 3)) * (n : ℝ) ^ (3 : ℝ) := by
      rw [← Real.rpow_add h0]; congr 1; ring
    rw [this, he, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  have he4 : e ≤ 1 / 4 := by
    have h5 : e ≤ (n : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    refine h5.trans ?_
    rw [Real.rpow_neg_one, one_div]; exact inv_anti₀ (by norm_num) h4
  have ht := S.level_nonneg ε n
  have ht1 : 3 * ((n : ℝ) ^ ε * χ n) ≤ 1 :=
    h2.2.trans (Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith [S.c_pos]))
  have hs : (1 : ℝ) ≤ √n := Real.one_le_sqrt.mpr hn1
  have hent : ∀ a b, |(Z n ω - truncZ μ Z χ ε n ω) a b| ≤ 2 * e := fun a b => by
    have hm : |meanE (μ n) (fun ω => Z n ω a b) ((n : ℝ) ^ ε * χ n)| ≤ e := by
      have := (h1 a b).2
      nlinarith [abs_nonneg (meanE (μ n) (fun ω => Z n ω a b) ((n : ℝ) ^ ε * χ n))]
    have h := truncM_close (H n) ht he4 (fun a b => (h1 a b).1) hc' a b hm
    refine h.trans ?_
    nlinarith
  have hN := norm_le_card_mul _ (by positivity : 0 < 2 * e) hent
  have hω' : (n : ℝ) ^ (-D₁) < ‖(Z n ω - truncZ μ Z χ ε n ω).map Complex.ofReal‖ := hω
  have hfin : (n : ℝ) * p n * (2 * e) ≤ (n : ℝ) ^ (-D₁) := by
    rw [← heq]
    have h6 : (n : ℝ) * p n ≤ n * (K * n) := mul_le_mul_of_nonneg_left (hp n) h0.le
    have h7 : 2 * K * (n * n) ≤ n * (n * n) := mul_le_mul_of_nonneg_right hK (by positivity)
    calc (n : ℝ) * p n * (2 * e) ≤ n * (K * n) * (2 * e) :=
          mul_le_mul_of_nonneg_right h6 (by positivity)
      _ = e * (2 * K * (n * n)) := by ring
      _ ≤ e * (n * (n * n)) := mul_le_mul_of_nonneg_left h7 he0.le
      _ = _ := by ring
  linarith

end Rand

end AnisotropicLocalLaws
