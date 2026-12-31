import AnisotropicLocalLaws.Truncation.Entries

/-! # Mixtures of matched matrix entries

`MatchPair` describes two arrays with independent coordinate pairs and four matching moments.
`mixZ` chooses each coordinate from one of the arrays according to a finite set.
`MatchPair.dropE_indep_pair` proves independence after removing the selected coordinate.
-/


open MeasureTheory Filter Finset ProbabilityTheory
open scoped BigOperators

namespace AnisotropicLocalLaws

/-! ### Independence on product spaces -/

section Indep
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {ι : Type*} [Fintype ι]

/-- Independence on `Ω` gives independence on `Ω'` along a measure-preserving map. -/
theorem iIndepFun_comp_mp {E : Type*} [MeasurableSpace E] {f : ι → Ω → E}
    (hf : ∀ i, Measurable (f i)) (h : iIndepFun f P) {g : Ω' → Ω} (hg : MeasurePreserving g Q P) :
    iIndepFun (fun i ω => f i (g ω)) Q := by
  refine (iIndepFun_iff_map_fun_eq_pi_map (f := fun i ω => f i (g ω))
    fun i => ((hf i).comp hg.measurable).aemeasurable).mpr ?_
  have h1 := (iIndepFun_iff_map_fun_eq_pi_map fun i => (hf i).aemeasurable).mp h
  have hm : Measurable fun ω i => f i ω := measurable_pi_iff.mpr hf
  have e : ∀ i, Q.map (fun ω => f i (g ω)) = P.map (f i) := fun i => by
    rw [← hg.map_eq, Measure.map_map (hf i) hg.measurable]; rfl
  simp_rw [e]
  rw [← h1, ← hg.map_eq, Measure.map_map hm hg.measurable]
  rfl

/-- If the `f i` are independent on `Ω` and the `g i` on `Ω'`, the pairs `(f i, g i)` are
independent on the product space. -/
theorem iIndepFun_prod_pair {f : ι → Ω → ℝ} {g : ι → Ω' → ℝ} (hf : ∀ i, Measurable (f i))
    (hg : ∀ i, Measurable (g i)) (h : iIndepFun f P) (h' : iIndepFun g Q) :
    iIndepFun (fun i (ω : Ω × Ω') => (f i ω.1, g i ω.2)) (P.prod Q) := by
  have hP : ∀ i, IsProbabilityMeasure (P.map (f i)) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (hf i).aemeasurable).mpr inferInstance
  have hQ : ∀ i, IsProbabilityMeasure (Q.map (g i)) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (hg i).aemeasurable).mpr inferInstance
  have hfm : Measurable fun ω i => f i ω := measurable_pi_iff.mpr hf
  have hgm : Measurable fun ω i => g i ω := measurable_pi_iff.mpr hg
  have hY : ∀ i, Measurable fun ω : Ω × Ω' => (f i ω.1, g i ω.2) := fun i =>
    ((hf i).comp measurable_fst).prodMk ((hg i).comp measurable_snd)
  refine (iIndepFun_iff_map_fun_eq_pi_map fun i => (hY i).aemeasurable).mpr ?_
  have h1 : ∀ i, (P.prod Q).map (fun ω => (f i ω.1, g i ω.2)) = (P.map (f i)).prod (Q.map (g i)) :=
    fun i => (Measure.map_prod_map P Q (hf i) (hg i)).symm
  simp_rw [h1]
  have h2 := (iIndepFun_iff_map_fun_eq_pi_map fun i => (hf i).aemeasurable).mp h
  have h2' := (iIndepFun_iff_map_fun_eq_pi_map fun i => (hg i).aemeasurable).mp h'
  have h3 := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι
    (fun i => P.map (f i)) (fun i => Q.map (g i))).symm
  have h4 := Measure.map_prod_map P Q hfm hgm
  rw [h2, h2'] at h4
  rw [← h3.map_eq, h4, Measure.map_map h3.measurable (hfm.prodMap hgm)]
  rfl

end Indep

/-! ### Matched arrays and their mixtures -/

section Mix
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- Two random matrices on one space whose pairs of entries are independent over the entries, with
the same moments 1-4, and one level `n^{-1/2} ≤ χ ≤ 1`, `χ ≤ n^{-c}` for large `n`. -/
structure MatchPair (μ : ∀ n, Measure (Ω n)) (p : ℕ → ℕ)
    (X Y : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ) (χ : ℕ → ℝ) (C4 c : ℝ) : Prop where
  C4_nonneg : 0 ≤ C4
  measX : ∀ n a b, Measurable fun ω => X n ω a b
  measY : ∀ n a b, Measurable fun ω => Y n ω a b
  lawX : ∀ n a b, EntryLaw (μ n) (fun ω => X n ω a b) n (χ n) C4
  lawY : ∀ n a b, EntryLaw (μ n) (fun ω => Y n ω a b) n (χ n) C4
  indep : ∀ n, iIndepFun (fun (q : Sx p n) ω => (X n ω q.1 q.2, Y n ω q.1 q.2)) (μ n)
  mom : ∀ n a b, ∀ k ∈ Finset.Icc 1 4, ∫ ω, Y n ω a b ^ k ∂(μ n) = ∫ ω, X n ω a b ^ k ∂(μ n)
  low : ∀ n : ℕ, (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ χ n
  le_one : ∀ n, χ n ≤ 1
  c_pos : 0 < c
  small : ∀ᶠ n : ℕ in atTop, χ n ≤ (n : ℝ) ^ (-c)

/-- **The interpolant**: the entries in `T` come from `X`, the others from `Y`. -/
def mixZ {p : ℕ → ℕ} (X Y : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ) (n : ℕ)
    (T : Finset (Sx p n)) (ω : Ω n) : Matrix (Fin n) (Fin (p n)) ℝ :=
  Matrix.of fun a b => if (a, b) ∈ T then X n ω a b else Y n ω a b

variable {μ : ∀ n, Measure (Ω n)} {p : ℕ → ℕ} {X Y : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χ : ℕ → ℝ} {C4 c : ℝ}

omit [∀ n, MeasurableSpace (Ω n)] in
theorem mixZ_univ (n : ℕ) (ω : Ω n) : mixZ X Y n univ ω = X n ω := by
  ext a b; simp [mixZ]

omit [∀ n, MeasurableSpace (Ω n)] in
theorem mixZ_empty (n : ℕ) (ω : Ω n) : mixZ X Y n ∅ ω = Y n ω := by
  ext a b; simp [mixZ]

omit [∀ n, MeasurableSpace (Ω n)] in
/-- The entry `q ∉ T` of the interpolant is the entry of `Y`. -/
theorem mixZ_notMem (n : ℕ) {T : Finset (Sx p n)} {q : Sx p n} (hq : q ∉ T) (ω : Ω n) :
    mixZ X Y n T ω q.1 q.2 = Y n ω q.1 q.2 := by simp [mixZ, hq]

omit [∀ n, MeasurableSpace (Ω n)] in
/-- **Adding `q` to `T` replaces the entry `q` by the entry of `X`.** -/
theorem mixZ_insert (n : ℕ) (T : Finset (Sx p n)) (q : Sx p n) (ω : Ω n) :
    mixZ X Y n (insert q T) ω = replaceRealEntry (mixZ X Y n T ω) q.1 q.2 (X n ω q.1 q.2) := by
  ext a b
  by_cases h : (a, b) = q
  · subst h; rw [replaceRealEntry_at]; simp [mixZ]
  · have h' : a ≠ q.1 ∨ b ≠ q.2 := by
      by_contra hc
      push Not at hc
      exact h (Prod.ext hc.1 hc.2)
    rw [replaceRealEntry_other _ _ _ _ _ _ h']
    simp [mixZ, h]

theorem MatchPair.measurable_mixZ (H : MatchPair μ p X Y χ C4 c) (n : ℕ) (T : Finset (Sx p n))
    (a : Fin n) (b : Fin (p n)) : Measurable fun ω => mixZ X Y n T ω a b := by
  by_cases h : (a, b) ∈ T
  · simpa [mixZ, h] using H.measX n a b
  · simpa [mixZ, h] using H.measY n a b

theorem MatchPair.measurable_pair (H : MatchPair μ p X Y χ C4 c) (n : ℕ) (q : Sx p n) :
    Measurable fun ω => (X n ω q.1 q.2, Y n ω q.1 q.2) :=
  (H.measX n q.1 q.2).prodMk (H.measY n q.1 q.2)

/-- **`Entries` for every selection of sets**, with one level and one constant. -/
theorem MatchPair.entries (H : MatchPair μ p X Y χ C4 c) (T : ∀ n, Finset (Sx p n)) :
    Entries μ p (fun n => mixZ X Y n (T n)) χ C4 c := by
  refine ⟨H.C4_nonneg, fun n a b => H.measurable_mixZ n (T n) a b, fun n a b => ?_, fun n => ?_,
    H.low, H.le_one, H.c_pos⟩
  · by_cases h : (a, b) ∈ T n
    · simpa [mixZ, h] using H.lawX n a b
    · simpa [mixZ, h] using H.lawY n a b
  · refine ((H.indep n).comp (fun q x => if q ∈ T n then x.1 else x.2) fun q => ?_).congr
      fun q => Eventually.of_forall fun ω => ?_
    · split_ifs
      · exact measurable_fst
      · exact measurable_snd
    · simp [mixZ]

/-- **The interpolant without the entry `q` is independent of the pair `(X_q, Y_q)`.** -/
theorem MatchPair.dropE_indep_pair (H : MatchPair μ p X Y χ C4 c) (n : ℕ) (T : Finset (Sx p n))
    (q : Sx p n) : IndepFun (fun ω => dropE (mixZ X Y n T ω) q)
      (fun ω => (X n ω q.1 q.2, Y n ω q.1 q.2)) (μ n) := by
  have h := (H.indep n).indepFun_finset (univ.erase q) {q} (by simp) (H.measurable_pair n)
  let f : (univ.erase q → ℝ × ℝ) → Sx p n → ℝ := fun w r =>
    if hr : r ∈ univ.erase q then if r ∈ T then (w ⟨r, hr⟩).1 else (w ⟨r, hr⟩).2 else 0
  have hf : Measurable f := measurable_pi_iff.mpr fun r => by
    change Measurable fun w : (univ.erase q → ℝ × ℝ) =>
      if hr : r ∈ univ.erase q then if r ∈ T then (w ⟨r, hr⟩).1 else (w ⟨r, hr⟩).2 else 0
    split_ifs with hr hS
    · exact measurable_fst.comp (measurable_pi_apply _)
    · exact measurable_snd.comp (measurable_pi_apply _)
    · exact measurable_const
  refine (h.comp hf (measurable_pi_apply (⟨q, mem_singleton_self q⟩ : ({q} : Finset (Sx p n))))).congr
    (Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun ω => rfl)
  funext r
  by_cases hr : r = q
  · subst hr; simp [f, dropE]
  · simp [f, dropE, hr, mixZ]

/-- The interpolant without `q` is independent of the new entry `X_q`. -/
theorem MatchPair.dropE_indep_new (H : MatchPair μ p X Y χ C4 c) (n : ℕ) (T : Finset (Sx p n))
    (q : Sx p n) : IndepFun (fun ω => dropE (mixZ X Y n T ω) q) (fun ω => X n ω q.1 q.2) (μ n) :=
  (H.dropE_indep_pair n T q).comp measurable_id measurable_fst

/-- For `q ∉ T` the interpolant without `q` is independent of its own entry `q`. -/
theorem MatchPair.dropE_indep_old (H : MatchPair μ p X Y χ C4 c) (n : ℕ) {T : Finset (Sx p n)}
    {q : Sx p n} (hq : q ∉ T) : IndepFun (fun ω => dropE (mixZ X Y n T ω) q)
      (fun ω => mixZ X Y n T ω q.1 q.2) (μ n) := by
  simp only [mixZ_notMem n hq]
  exact (H.dropE_indep_pair n T q).comp measurable_id measurable_snd

/-- For `q ∉ T` the entry `q` of the interpolant and the new entry have the same moments 1-4. -/
theorem MatchPair.moments (H : MatchPair μ p X Y χ C4 c) (n : ℕ) {T : Finset (Sx p n)}
    {q : Sx p n} (hq : q ∉ T) {k : ℕ} (hk : k ∈ Finset.Icc 1 4) :
    ∫ ω, mixZ X Y n T ω q.1 q.2 ^ k ∂(μ n) = ∫ ω, X n ω q.1 q.2 ^ k ∂(μ n) := by
  simp only [mixZ_notMem n hq]
  exact H.mom n q.1 q.2 k hk

end Mix

end AnisotropicLocalLaws
