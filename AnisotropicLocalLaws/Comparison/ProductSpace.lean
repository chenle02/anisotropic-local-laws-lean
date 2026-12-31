import AnisotropicLocalLaws.Comparison.MixedMatrices
import AnisotropicLocalLaws.Truncation.BoundedLaw

/-! # Product-space realization of matched ensembles

`ProdΩ` combines two probability spaces with independent sign coordinates.
`prodX` and `prodY` use the original arrays above a cutoff and common signs below it.
`matchPair_prod` proves that a suitable cutoff gives a matched pair under the product measure.
-/


open MeasureTheory Filter Finset ProbabilityTheory
open scoped BigOperators

namespace AnisotropicLocalLaws

section Space
variable {Ω Ω' : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Ω' n)]

/-- `Ω n × Ω' n`, and one fair coin for each entry. -/
abbrev ProdΩ (Ω Ω' : ℕ → Type*) (p : ℕ → ℕ) (n : ℕ) := (Ω n × Ω' n) × (Sx p n → Bool)

/-- The product measure. -/
noncomputable def prodMu (μ : ∀ n, Measure (Ω n)) (μ' : ∀ n, Measure (Ω' n)) (p : ℕ → ℕ) (n : ℕ) :
    Measure (ProdΩ Ω Ω' p n) :=
  ((μ n).prod (μ' n)).prod (Measure.pi fun _ : Sx p n => WalkShapeCount.coin)

instance prodMu_isProbabilityMeasure {μ : ∀ n, Measure (Ω n)} {μ' : ∀ n, Measure (Ω' n)}
    [∀ n, IsProbabilityMeasure (μ n)] [∀ n, IsProbabilityMeasure (μ' n)] {p : ℕ → ℕ} (n : ℕ) :
    IsProbabilityMeasure (prodMu μ μ' p n) := by
  unfold prodMu; infer_instance

/-- The matrix of signs `± n^{-1/2}`. -/
noncomputable def prodSign (p : ℕ → ℕ) (n : ℕ) (b : Sx p n → Bool) : Matrix (Fin n) (Fin (p n)) ℝ :=
  Matrix.of fun i j => signE ((n : ℝ) ^ (-(1 / 2) : ℝ)) (b (i, j))

/-- `Z` for `n ≥ n₀`, the signs for `n < n₀`. -/
noncomputable def prodX (Ω' : ℕ → Type*) {p : ℕ → ℕ}
    (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ) (n₀ n : ℕ)
    (ω : ProdΩ Ω Ω' p n) : Matrix (Fin n) (Fin (p n)) ℝ :=
  if n₀ ≤ n then Z n ω.1.1 else prodSign p n ω.2

/-- `Ž` for `n ≥ n₀`, the same signs for `n < n₀`. -/
noncomputable def prodY (Ω : ℕ → Type*) {p : ℕ → ℕ}
    (Zm : ∀ n, Ω' n → Matrix (Fin n) (Fin (p n)) ℝ) (n₀ n : ℕ)
    (ω : ProdΩ Ω Ω' p n) : Matrix (Fin n) (Fin (p n)) ℝ :=
  if n₀ ≤ n then Zm n ω.1.2 else prodSign p n ω.2

/-- The common level: `max χ χ'` for `n ≥ n₀`, and `1` for `n < n₀`. -/
noncomputable def prodChi (χ χ' : ℕ → ℝ) (n₀ n : ℕ) : ℝ := if n₀ ≤ n then max (χ n) (χ' n) else 1

variable {μ : ∀ n, Measure (Ω n)} {μ' : ∀ n, Measure (Ω' n)} [∀ n, IsProbabilityMeasure (μ n)]
  [∀ n, IsProbabilityMeasure (μ' n)] {p : ℕ → ℕ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {Zm : ∀ n, Ω' n → Matrix (Fin n) (Fin (p n)) ℝ} {χ χ' : ℕ → ℝ} {C4 c c' : ℝ}

omit [∀ n, IsProbabilityMeasure (μ n)] in
/-- The projection to the space of `Z`. -/
theorem mp_prod_one (n : ℕ) :
    MeasurePreserving (fun ω : ProdΩ Ω Ω' p n => ω.1.1) (prodMu μ μ' p n) (μ n) :=
  (measurePreserving_fst (μ := μ n) (ν := μ' n)).comp measurePreserving_fst

/-- The projection to the space of `Ž`. -/
theorem mp_prod_two (n : ℕ) :
    MeasurePreserving (fun ω : ProdΩ Ω Ω' p n => ω.1.2) (prodMu μ μ' p n) (μ' n) :=
  (measurePreserving_snd (μ := μ n) (ν := μ' n)).comp measurePreserving_fst

/-- The projection to the coins. -/
theorem mp_prod_coin (n : ℕ) :
    MeasurePreserving (fun ω : ProdΩ Ω Ω' p n => ω.2) (prodMu μ μ' p n)
      (Measure.pi fun _ : Sx p n => WalkShapeCount.coin) := measurePreserving_snd

/-- Each scaled sign is centered, has variance `1/n`, and satisfies the entry moment bounds. -/
theorem prodSign_C1 (n : ℕ) (a : Fin n) (b : Fin (p n)) (hC : 1 ≤ C4) :
    NormalizedEntry (prodMu μ μ' p n) (fun ω => prodSign p n ω.2 a b) n C4 := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by have := a.2; omega)
  exact ((signE_C1 hn hC).comp_mp
    (measurePreserving_eval (fun _ : Sx p n => WalkShapeCount.coin) (a, b))).comp_mp
      (mp_prod_coin n)

theorem prodSign_abs_le (n : ℕ) (b : Sx p n → Bool) (i : Fin n) (j : Fin (p n)) :
    |prodSign p n b i j| ≤ 1 := by
  have h0 := Real.rpow_nonneg (Nat.cast_nonneg n) (-(1 / 2) : ℝ)
  simp only [prodSign, Matrix.of_apply, signE]
  split_ifs
  · rw [abs_of_nonneg h0]; exact half_le_one n
  · rw [abs_neg, abs_of_nonneg h0]; exact half_le_one n

omit [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Ω' n)] in
theorem prodX_big {n₀ n : ℕ} (hn : n₀ ≤ n) :
    prodX Ω' Z n₀ n = fun ω : ProdΩ Ω Ω' p n => Z n ω.1.1 := by funext ω; simp [prodX, hn]

omit [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Ω' n)] in
theorem prodY_big {n₀ n : ℕ} (hn : n₀ ≤ n) :
    prodY Ω Zm n₀ n = fun ω : ProdΩ Ω Ω' p n => Zm n ω.1.2 := by funext ω; simp [prodY, hn]

omit [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Ω' n)] in
theorem prodX_small {n₀ n : ℕ} (hn : ¬ n₀ ≤ n) :
    prodX Ω' Z n₀ n = fun ω : ProdΩ Ω Ω' p n => prodSign p n ω.2 := by funext ω; simp [prodX, hn]

omit [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Ω' n)] in
theorem prodY_small {n₀ n : ℕ} (hn : ¬ n₀ ≤ n) :
    prodY Ω Zm n₀ n = fun ω : ProdΩ Ω Ω' p n => prodSign p n ω.2 := by funext ω; simp [prodY, hn]

/-- For `n ≥ n₀`, `E f(Z)` is the same on both spaces. -/
theorem integral_prodX {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n₀ n : ℕ}
    (hn : n₀ ≤ n) (f : Matrix (Fin n) (Fin (p n)) ℝ → E) :
    ∫ ω, f (prodX Ω' Z n₀ n ω) ∂(prodMu μ μ' p n) = ∫ ω, f (Z n ω) ∂(μ n) := by
  rw [prodX_big hn]
  unfold prodMu
  rw [integral_fun_fst (μ := (μ n).prod (μ' n)) (fun w : Ω n × Ω' n => f (Z n w.1)),
    integral_fun_fst (μ := μ n) (fun w => f (Z n w))]
  simp

/-- For `n ≥ n₀`, `E f(Ž)` is the same on both spaces. -/
theorem integral_prodY {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n₀ n : ℕ}
    (hn : n₀ ≤ n) (f : Matrix (Fin n) (Fin (p n)) ℝ → E) :
    ∫ ω, f (prodY Ω Zm n₀ n ω) ∂(prodMu μ μ' p n) = ∫ ω, f (Zm n ω) ∂(μ' n) := by
  rw [prodY_big hn]
  unfold prodMu
  rw [integral_fun_fst (μ := (μ n).prod (μ' n)) (fun w : Ω n × Ω' n => f (Zm n w.2)),
    integral_fun_snd (ν := μ' n) (fun w => f (Zm n w))]
  simp

/-- **The product family**: for `Z` and an arbitrary matched `Ž` as in `GreenComparison`, some `n₀`
makes the two matrices on the product space a `MatchPair`, with the level `max χ χ'` for `n ≥ n₀`,
the constant `max C₄ 1` and the exponent `min c c'`. -/
theorem matchPair_prod (H : SuppEv μ p Z χ C4 c) (Hm : SuppEv μ' p Zm χ' C4 c')
    (hmom : ∀ᶠ n : ℕ in atTop, ∀ a b, ∀ k ∈ Finset.Icc 1 4,
      ∫ ω, Zm n ω a b ^ k ∂(μ' n) = ∫ ω, Z n ω a b ^ k ∂(μ n)) :
    ∃ n₀ : ℕ, MatchPair (prodMu μ μ' p) p (prodX Ω' Z n₀) (prodY Ω Zm n₀) (prodChi χ χ' n₀)
      (max C4 1) (min c c') := by
  obtain ⟨n₀, h₀⟩ := eventually_atTop.mp
    ((H.ev.and Hm.ev).and (hmom.and (eventually_ge_atTop 1)))
  have hc : 0 < min c c' := lt_min H.c_pos Hm.c_pos
  have hχb : ∀ n, n₀ ≤ n → prodChi χ χ' n₀ n = max (χ n) (χ' n) := fun n hn => by simp [prodChi, hn]
  have hχs : ∀ n, ¬ n₀ ≤ n → prodChi χ χ' n₀ n = 1 := fun n hn => by simp [prodChi, hn]
  have hr : ∀ n, n₀ ≤ n → prodChi χ χ' n₀ n ≤ (n : ℝ) ^ (-min c c') := fun n hn => by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (h₀ n hn).2.2
    rw [hχb n hn]
    exact max_le ((h₀ n hn).1.1.2.2.2.trans
        (Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg (min_le_left _ _))))
      ((h₀ n hn).1.2.2.2.2.trans
        (Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg (min_le_right _ _))))
  have hX : ∀ n a b, NormalizedEntry (prodMu μ μ' p n) (fun ω => prodX Ω' Z n₀ n ω a b) n (max C4 1) ∧
      ∀ ω, |prodX Ω' Z n₀ n ω a b| ≤ prodChi χ χ' n₀ n := fun n a b => by
    by_cases hn : n₀ ≤ n
    · rw [prodX_big hn, hχb n hn]
      have h1 := ((h₀ n hn).1.1.1.entry a b).comp_mp (mp_prod_one (μ := μ) (μ' := μ') (p := p) n)
      exact ⟨⟨h1.meas, h1.int4, h1.mean, h1.var, h1.fourth.trans
        (by gcongr; exact le_max_left _ _)⟩,
        fun ω => ((h₀ n hn).1.1.2.1 ω.1.1 a b).trans (le_max_left _ _)⟩
    · rw [prodX_small hn, hχs n hn]
      exact ⟨prodSign_C1 n a b (le_max_right _ _), fun ω => prodSign_abs_le n ω.2 a b⟩
  have hY : ∀ n a b, NormalizedEntry (prodMu μ μ' p n) (fun ω => prodY Ω Zm n₀ n ω a b) n (max C4 1) ∧
      ∀ ω, |prodY Ω Zm n₀ n ω a b| ≤ prodChi χ χ' n₀ n := fun n a b => by
    by_cases hn : n₀ ≤ n
    · rw [prodY_big hn, hχb n hn]
      have h1 := ((h₀ n hn).1.2.1.entry a b).comp_mp (mp_prod_two (μ := μ) (μ' := μ') (p := p) n)
      exact ⟨⟨h1.meas, h1.int4, h1.mean, h1.var, h1.fourth.trans
        (by gcongr; exact le_max_left _ _)⟩,
        fun ω => ((h₀ n hn).1.2.2.1 ω.1.2 a b).trans (le_max_right _ _)⟩
    · rw [prodY_small hn, hχs n hn]
      exact ⟨prodSign_C1 n a b (le_max_right _ _), fun ω => prodSign_abs_le n ω.2 a b⟩
  refine ⟨n₀, H.C4_nonneg.trans (le_max_left _ _), fun n a b => (hX n a b).1.meas,
    fun n a b => (hY n a b).1.meas, fun n a b => (hX n a b).1.law (hX n a b).2,
    fun n a b => (hY n a b).1.law (hY n a b).2, fun n => ?_, fun n a b k hk => ?_, fun n => ?_,
    fun n => ?_, hc, eventually_atTop.mpr ⟨n₀, hr⟩⟩
  · by_cases hn : n₀ ≤ n
    · rw [prodX_big hn, prodY_big hn]
      exact iIndepFun_comp_mp (P := (μ n).prod (μ' n)) (Q := prodMu μ μ' p n) (g := Prod.fst)
        (f := fun (q : Sx p n) (w : Ω n × Ω' n) => (Z n w.1 q.1 q.2, Zm n w.2 q.1 q.2))
        (fun q => ((H.meas n q.1 q.2).comp measurable_fst).prodMk
          ((Hm.meas n q.1 q.2).comp measurable_snd))
        (iIndepFun_prod_pair (f := fun (q : Sx p n) w => Z n w q.1 q.2)
          (g := fun (q : Sx p n) w => Zm n w q.1 q.2) (fun q => H.meas n q.1 q.2)
          (fun q => Hm.meas n q.1 q.2)
          (h₀ n hn).1.1.1.indep (h₀ n hn).1.2.1.indep) measurePreserving_fst
    · rw [prodX_small hn, prodY_small hn]
      have hs : Measurable (signE ((n : ℝ) ^ (-(1 / 2) : ℝ))) := measurable_from_top
      have h1 : iIndepFun (fun (q : Sx p n) (b : Sx p n → Bool) =>
          signE ((n : ℝ) ^ (-(1 / 2) : ℝ)) (b q))
          (Measure.pi fun _ : Sx p n => WalkShapeCount.coin) :=
        iIndepFun_pi (X := fun _ : Sx p n => signE ((n : ℝ) ^ (-(1 / 2) : ℝ)))
          fun _ => hs.aemeasurable
      exact (iIndepFun_comp_mp (fun q => hs.comp (measurable_pi_apply q)) h1
        (mp_prod_coin (μ := μ) (μ' := μ') n)).comp (fun _ x => (x, x))
          fun _ => measurable_id.prodMk measurable_id
  · by_cases hn : n₀ ≤ n
    · exact (integral_prodY hn fun M => M a b ^ k).trans
        (((h₀ n hn).2.1 a b k hk).trans (integral_prodX hn fun M => M a b ^ k).symm)
    · rw [prodX_small hn, prodY_small hn]
  · by_cases hn : n₀ ≤ n
    · rw [hχb n hn]; exact (h₀ n hn).1.1.2.2.1.trans (le_max_left _ _)
    · rw [hχs n hn]; exact half_le_one n
  · by_cases hn : n₀ ≤ n
    · exact (hr n hn).trans (Real.rpow_le_one_of_one_le_of_nonpos
        (by exact_mod_cast (h₀ n hn).2.2) (by linarith))
    · exact (hχs n hn).le

end Space

end AnisotropicLocalLaws
