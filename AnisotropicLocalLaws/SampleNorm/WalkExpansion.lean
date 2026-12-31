import Mathlib.Probability.Independence.Integration
import AnisotropicLocalLaws.SampleNorm.Dilation

/-! # Walk expansions and singleton elimination

`trace_pow_eq_sum_closedWalks` expands a matrix trace as a sum of walk products.
`walkProd_dilation_eq_zero_of_not_crosses` eliminates steps within a dilation block.
`integral_prod_labels_eq_prod_moments` factors expectations over distinct entries.
`integral_walkProd_dilation_eq_zero_of_singleton` eliminates walks using an entry once.
-/

open scoped BigOperators

namespace AnisotropicLocalLaws.WalkExpansion

section Expansion

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]

/-- The product of the matrix entries along a walk of length k, recorded by k + 1 vertices. -/
def walkProd (M : Matrix ι ι R) {k : ℕ} (w : Fin (k + 1) → ι) : R :=
  ∏ t : Fin k, M (w t.castSucc) (w t.succ)

omit [Fintype ι] [DecidableEq ι] in
/-- Prepending a vertex prepends one step to the product. This is the
induction step of the expansion. -/
theorem walkProd_cons (M : Matrix ι ι R) {k : ℕ} (a : ι) (u : Fin (k + 1) → ι) :
    walkProd M (Fin.cons a u : Fin (k + 2) → ι) = M a (u 0) * walkProd M u := by
  unfold walkProd
  rw [Fin.prod_univ_succ]
  congr 1

/-- The (i,j) entry of M^k is the sum of the weights of all length-k walks from i to j. -/
theorem pow_apply_eq_sum_walks (M : Matrix ι ι R) (k : ℕ) (i j : ι) :
    (M ^ k) i j = ∑ w : Fin (k + 1) → ι,
      if w 0 = i ∧ w (Fin.last k) = j then walkProd M w else 0 := by
  induction k generalizing i with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    rw [← (Equiv.funUnique (Fin 1) ι).symm.sum_comp]
    simp only [walkProd, Finset.univ_eq_empty, Finset.prod_empty]
    rw [Finset.sum_eq_single j]
    · rcases eq_or_ne i j with rfl | h
      · simp
      · simp [h, h.symm]
    · intro b _ hb; simp [hb]
    · simp
  | succ k ih =>
    have hce : ∀ (a : ι) (u : Fin (k + 1) → ι),
        (Fin.consEquiv fun _ : Fin (k + 2) => ι) (a, u) = Fin.cons a u := fun _ _ => rfl
    have hl : ∀ (a : ι) (u : Fin (k + 1) → ι),
        (Fin.cons a u : Fin (k + 2) → ι) (Fin.last (k + 1)) = u (Fin.last k) := by
      intro a u
      rw [← Fin.succ_last, Fin.cons_succ]
    rw [pow_succ', Matrix.mul_apply]
    calc ∑ l, M i l * (M ^ k) l j
        = ∑ l, ∑ u : Fin (k + 1) → ι,
            M i l * (if u 0 = l ∧ u (Fin.last k) = j then walkProd M u else 0) := by
          simp_rw [ih, Finset.mul_sum]
      _ = ∑ u : Fin (k + 1) → ι, ∑ l,
            M i l * (if u 0 = l ∧ u (Fin.last k) = j then walkProd M u else 0) :=
          Finset.sum_comm
      _ = ∑ u : Fin (k + 1) → ι,
            if u (Fin.last k) = j then M i (u 0) * walkProd M u else 0 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_eq_single (u 0)]
          · by_cases h : u (Fin.last k) = j <;> simp [h]
          · intro b _ hb
            simp [Ne.symm hb]
          · simp
      _ = ∑ w : Fin (k + 2) → ι,
            if w 0 = i ∧ w (Fin.last (k + 1)) = j then walkProd M w else 0 := by
          rw [← (Fin.consEquiv fun _ : Fin (k + 2) => ι).sum_comp, Fintype.sum_prod_type,
            Finset.sum_eq_single i]
          · refine Finset.sum_congr rfl fun u _ => ?_
            rw [hce, hl, walkProd_cons, Fin.cons_zero]
            simp
          · intro b _ hb
            refine Finset.sum_eq_zero fun u _ => ?_
            rw [hce, Fin.cons_zero]
            simp [hb]
          · simp


/-- The trace of M^k is the sum of walk products over closed length-k vertex sequences,
including the length-zero case. -/
theorem trace_pow_eq_sum_closedWalks (M : Matrix ι ι R) (k : ℕ) :
    Matrix.trace (M ^ k) = ∑ w : Fin (k + 1) → ι,
      if w 0 = w (Fin.last k) then walkProd M w else 0 := by
  unfold Matrix.trace
  simp only [Matrix.diag_apply, pow_apply_eq_sum_walks]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_eq_single (w 0)]
  · simp only [true_and]
    exact if_congr eq_comm rfl rfl
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

end Expansion

section Bipartite

open AnisotropicLocalLaws.SampleDilation

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]

/-- A step `x → y` of the dilation's index set `p ⊕ n` *crosses blocks* when
its endpoints lie in different summands. -/
def Crosses (x y : p ⊕ n) : Prop := x.isLeft ≠ y.isLeft

instance (x y : p ⊕ n) : Decidable (Crosses x y) := by
  unfold Crosses
  infer_instance

omit [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p] in
/-- Dilation entries vanish when their two indices belong to the same block. -/
theorem dilation_apply_eq_zero_of_not_crosses (X : Matrix n p ℂ) {x y : p ⊕ n}
    (h : ¬ Crosses x y) : dilation X x y = 0 := by
  cases x <;> cases y <;> simp_all [Crosses, dilation]

omit [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p] in
/-- A dilation walk product vanishes if any step stays within one block. -/
theorem walkProd_dilation_eq_zero_of_not_crosses (X : Matrix n p ℂ) {k : ℕ}
    (w : Fin (k + 1) → p ⊕ n) (h : ∃ t : Fin k, ¬ Crosses (w t.castSucc) (w t.succ)) :
    walkProd (dilation X) w = 0 := by
  obtain ⟨t, ht⟩ := h
  exact Finset.prod_eq_zero (Finset.mem_univ t) (dilation_apply_eq_zero_of_not_crosses X ht)

end Bipartite

section Singleton

open MeasureTheory ProbabilityTheory

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [DecidableEq E]

/-- A product indexed by step labels equals the product over distinct labels of each
factor raised to its multiplicity. -/
theorem prod_labels_eq_prod_powers {M : Type*} [CommMonoid M] (f : E → M) {k : ℕ}
    (lab : Fin k → E) :
    ∏ t, f (lab t) = ∏ e ∈ Finset.univ.image lab,
      f e ^ (Finset.univ.filter fun t => lab t = e).card :=
  Finset.prod_comp f lab

/-- For independent measurable centred real variables, a product indexed by labels
has integral zero if one label occurs exactly once. -/
theorem integral_prod_labels_eq_zero_of_singleton (g : E → Ω → ℝ) (hind : iIndepFun g μ)
    (hmeas : ∀ e, Measurable (g e)) (hcent : ∀ e, ∫ ω, g e ω ∂μ = 0) {k : ℕ}
    (lab : Fin k → E) (e₀ : E) (h1 : (Finset.univ.filter fun t => lab t = e₀).card = 1) :
    ∫ ω, ∏ t, g (lab t) ω ∂μ = 0 := by
  set S : Finset E := Finset.univ.image lab with hS
  set m : E → ℕ := fun e => (Finset.univ.filter fun t => lab t = e).card with hm
  have he₀ : e₀ ∈ S := by
    obtain ⟨t, ht⟩ := Finset.card_eq_one.mp h1
    have : t ∈ Finset.univ.filter fun t => lab t = e₀ := by rw [ht]; exact Finset.mem_singleton_self t
    rw [Finset.mem_filter] at this
    exact Finset.mem_image.mpr ⟨t, Finset.mem_univ t, this.2⟩
  have hm₀ : m e₀ = 1 := h1
  let h : E → Ω → ℝ := fun e ω => g e ω ^ m e
  have hpt : ∀ ω, ∏ t, g (lab t) ω = (∏ e ∈ S.erase e₀, h e ω) * g e₀ ω := by
    intro ω
    rw [prod_labels_eq_prod_powers (fun e => g e ω) lab, ← Finset.mul_prod_erase S _ he₀]
    change g e₀ ω ^ m e₀ * _ = _
    rw [hm₀, pow_one, mul_comm]
  have hhmeas : ∀ e, Measurable (h e) := fun e => (hmeas e).pow_const _
  have hind' : iIndepFun h μ :=
    hind.comp (fun e (x : ℝ) => x ^ m e) (fun e => measurable_id.pow_const _)
  have hindep : IndepFun (∏ e ∈ S.erase e₀, h e) (h e₀) μ :=
    hind'.indepFun_finsetProd_of_notMem hhmeas (Finset.notMem_erase e₀ S)
  have hh₀ : h e₀ = g e₀ := by
    funext ω
    change g e₀ ω ^ m e₀ = g e₀ ω
    rw [hm₀, pow_one]
  rw [hh₀] at hindep
  have hprodmeas : Measurable (∏ e ∈ S.erase e₀, h e) := by
    have := Finset.measurable_prod (S.erase e₀) (fun e _ => hhmeas e)
    simpa [← Finset.prod_apply] using this
  simp_rw [hpt]
  have key := hindep.integral_fun_mul_eq_mul_integral hprodmeas.aestronglyMeasurable
    (hmeas e₀).aestronglyMeasurable
  simp only [Finset.prod_apply] at key
  rw [key, hcent e₀, mul_zero]

/-- For a finite independent measurable family on a probability space, the integral
of a product indexed by labels equals the product of the corresponding multiplicity moments. -/
theorem integral_prod_labels_eq_prod_moments [Fintype E] [IsProbabilityMeasure μ]
    (g : E → Ω → ℝ) (hind : iIndepFun g μ) (hmeas : ∀ e, Measurable (g e)) {k : ℕ}
    (lab : Fin k → E) :
    ∫ ω, ∏ t, g (lab t) ω ∂μ
      = ∏ e, ∫ ω, g e ω ^ (Finset.univ.filter fun t => lab t = e).card ∂μ := by
  set m : E → ℕ := fun e => (Finset.univ.filter fun t => lab t = e).card with hm
  have hpt : ∀ ω, ∏ t, g (lab t) ω = ∏ e, g e ω ^ m e := by
    intro ω
    rw [prod_labels_eq_prod_powers (fun e => g e ω) lab]
    refine Finset.prod_subset (Finset.subset_univ _) fun e _ he => ?_
    have : m e = 0 := by
      change (Finset.univ.filter fun t => lab t = e).card = 0
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro t _ ht
      exact he (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht⟩)
    change g e ω ^ m e = 1
    rw [this, pow_zero]
  have hind' : iIndepFun (fun e ω => g e ω ^ m e) μ :=
    hind.comp (fun e (x : ℝ) => x ^ m e) (fun e => measurable_id.pow_const _)
  simp_rw [hpt]
  exact hind'.integral_fun_prod_eq_prod_integral
    (fun e => ((hmeas e).pow_const _).aestronglyMeasurable)

end Singleton

section DilationSingleton

open MeasureTheory ProbabilityTheory AnisotropicLocalLaws.SampleDilation

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]

/-- The entry of `X` that a step of the dilation reads, as an index `(i, a)`
of `X : Matrix n p`; `none` for a within-block step, whose entry is zero. The
two orientations `inl a → inr i` and `inr i → inl a` read the same entry: the
label is the UNORIENTED edge `{inl a, inr i}`. -/
def entryIndex : p ⊕ n → p ⊕ n → Option (n × p) := fun x y =>
  x.casesOn (fun a => y.casesOn (fun _ => none) (fun i => some (i, a)))
    (fun i => y.casesOn (fun a => some (i, a)) (fun _ => none))

omit [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p] in
/-- A step reads an entry of `X` exactly when it crosses blocks. -/
theorem entryIndex_ne_none_iff (x y : p ⊕ n) : entryIndex x y ≠ none ↔ Crosses x y := by
  cases x <;> cases y <;> simp [entryIndex, Crosses]

/-- The complex sample matrix with real entries `x (i, a)`. -/
def realSample (x : n × p → ℝ) : Matrix n p ℂ := Matrix.of fun i a => (x (i, a) : ℂ)

/-- The real value read at an entry label, zero for a within-block step. -/
def entryValue (x : n × p → ℝ) : Option (n × p) → ℝ := fun o => o.elim 0 x

omit [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p] in
/-- Every entry of the dilation of a real sample is the real value at the
step's (unoriented) entry label. The adjoint block contributes `conj x = x`. -/
theorem dilation_realSample_apply (x : n × p → ℝ) (u v : p ⊕ n) :
    dilation (realSample x) u v = (entryValue x (entryIndex u v) : ℂ) := by
  cases u <;> cases v <;>
    simp [dilation, realSample, entryValue, entryIndex, Matrix.conjTranspose_apply]

omit [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p] in
/-- The walk product of the dilation of a real sample is the real product of
the entry values read along the walk. -/
theorem walkProd_dilation_realSample (x : n × p → ℝ) {k : ℕ} (w : Fin (k + 1) → p ⊕ n) :
    walkProd (dilation (realSample x)) w
      = ((∏ t : Fin k, entryValue x (entryIndex (w t.castSucc) (w t.succ)) : ℝ) : ℂ) := by
  unfold walkProd
  rw [Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun t _ => dilation_realSample_apply x _ _

omit [Fintype n] [Fintype p] in
/-- For independent measurable centred real entries, the expected dilation walk product
vanishes if one matrix entry is traversed exactly once, in either orientation. -/
theorem integral_walkProd_dilation_eq_zero_of_singleton {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (x : n × p → Ω → ℝ) (hind : iIndepFun x μ)
    (hmeas : ∀ e, Measurable (x e)) (hcent : ∀ e, ∫ ω, x e ω ∂μ = 0) {k : ℕ}
    (w : Fin (k + 1) → p ⊕ n) (e₀ : n × p)
    (h1 : (Finset.univ.filter fun t : Fin k =>
      entryIndex (w t.castSucc) (w t.succ) = some e₀).card = 1) :
    ∫ ω, walkProd (dilation (realSample fun e => x e ω)) w ∂μ = 0 := by
  simp_rw [walkProd_dilation_realSample]
  rw [integral_complex_ofReal]
  norm_cast
  by_cases hall : ∀ t : Fin k, entryIndex (w t.castSucc) (w t.succ) ≠ none
  · let lab : Fin k → n × p := fun t => (entryIndex (w t.castSucc) (w t.succ)).getD e₀
    have hlab : ∀ t, entryIndex (w t.castSucc) (w t.succ) = some (lab t) := by
      intro t
      have := hall t
      change _ = some ((entryIndex (w t.castSucc) (w t.succ)).getD e₀)
      revert this
      cases entryIndex (w t.castSucc) (w t.succ) <;> simp
    have hval : ∀ ω t, entryValue (fun e => x e ω) (entryIndex (w t.castSucc) (w t.succ))
        = x (lab t) ω := by
      intro ω t
      rw [hlab t]
      rfl
    simp_rw [hval]
    refine integral_prod_labels_eq_zero_of_singleton x hind hmeas hcent lab e₀ ?_
    rw [← h1]
    congr 1
    ext t
    simp [hlab t]
  · push Not at hall
    obtain ⟨t, ht⟩ := hall
    have hz : ∀ ω, ∏ s : Fin k, entryValue (fun e => x e ω) (entryIndex (w s.castSucc) (w s.succ))
        = 0 := by
      intro ω
      refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
      rw [ht]
      rfl
    simp_rw [hz]
    simp

end DilationSingleton

end AnisotropicLocalLaws.WalkExpansion
