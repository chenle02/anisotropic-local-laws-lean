import AnisotropicLocalLaws.Probability.SupportMoments
import AnisotropicLocalLaws.SampleNorm.Markov
import AnisotropicLocalLaws.SampleNorm.WalkExpansion

/-! # Expected trace powers and surviving walks

`integrable_walkProd` establishes integrability for bounded measurable entries.
`integral_trace_pow_eq_sum_surviving` restricts the expected trace to closed alternating
walks with no singly used entry, assuming independence and centering.
`norm_integral_trace_pow_le` bounds the expected trace by the sum of surviving walk weights.
-/

open scoped BigOperators
open MeasureTheory ProbabilityTheory AnisotropicLocalLaws.SampleDilation AnisotropicLocalLaws.WalkExpansion

namespace AnisotropicLocalLaws.WalkTraceExpectation

section Walks

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]

variable (n p) in
/-- The closed walks of length `k` on `p ⊕ n`, as vertex sequences. -/
def closedWalks (k : ℕ) : Finset (Fin (k + 1) → p ⊕ n) :=
  Finset.univ.filter fun w => w 0 = w (Fin.last k)

/-- The number of steps of `w` that read the entry `e = (i, a)`, i.e. traverse
the UNORIENTED edge `{inl a, inr i}` in either direction. -/
def edgeCount {k : ℕ} (w : Fin (k + 1) → p ⊕ n) (e : n × p) : ℕ :=
  (Finset.univ.filter fun t : Fin k => entryIndex (w t.castSucc) (w t.succ) = some e).card

/-- The distinct entries (unoriented cross-block edges) read by `w`. -/
def edges {k : ℕ} (w : Fin (k + 1) → p ⊕ n) : Finset (n × p) :=
  Finset.univ.filter fun e => edgeCount w e ≠ 0

/-- A walk *survives* when it is closed, every step crosses blocks, and no
entry is read exactly once. -/
def Survives {k : ℕ} (w : Fin (k + 1) → p ⊕ n) : Prop :=
  w 0 = w (Fin.last k) ∧ (∀ t : Fin k, Crosses (w t.castSucc) (w t.succ)) ∧
    ∀ e : n × p, edgeCount w e ≠ 1

instance {k : ℕ} : DecidablePred (Survives (n := n) (p := p) (k := k)) := fun w => by
  unfold Survives
  infer_instance

variable (n p) in
/-- The surviving walks of length `k`, as a decidable filter. -/
def survivingWalks (k : ℕ) : Finset (Fin (k + 1) → p ⊕ n) :=
  Finset.univ.filter Survives

end Walks

section Integrability

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

omit [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p] in
/-- The value read at a fixed label is a measurable function of the sample. -/
theorem measurable_entryValue (x : n × p → Ω → ℝ) (hmeas : ∀ e, Measurable (x e))
    (o : Option (n × p)) : Measurable fun ω => entryValue (fun e => x e ω) o := by
  cases o with
  | none => exact measurable_const
  | some e => exact hmeas e

omit [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p] in
/-- A bounded sample reads bounded values, including the zero of a
within-block step. -/
theorem abs_entryValue_le (x : n × p → ℝ) (q : ℝ) (hb : ∀ e, |x e| ≤ q)
    (o : Option (n × p)) : |entryValue x o| ≤ |q| := by
  cases o with
  | none => simp [entryValue]
  | some e => exact (hb e).trans (le_abs_self q)

omit [DecidableEq n] [DecidableEq p] in
/-- Bounded measurable entries on a finite measure space give integrable walk products. -/
theorem integrable_walkProd [IsFiniteMeasure μ] (x : n × p → Ω → ℝ)
    (hmeas : ∀ e, Measurable (x e)) (q : ℝ) (hb : ∀ e, ∀ᵐ ω ∂μ, |x e ω| ≤ q) {k : ℕ}
    (w : Fin (k + 1) → p ⊕ n) :
    Integrable (fun ω => walkProd (dilation (realSample fun e => x e ω)) w) μ := by
  simp_rw [walkProd_dilation_realSample]
  refine Integrable.ofReal ?_
  have hm : Measurable fun ω =>
      ∏ t : Fin k, entryValue (fun e => x e ω) (entryIndex (w t.castSucc) (w t.succ)) :=
    Finset.measurable_prod _ fun t _ => measurable_entryValue x hmeas _
  refine Integrable.of_bound hm.aestronglyMeasurable (|q| ^ k) ?_
  have hbd : ∀ ω, (∀ e, |x e ω| ≤ q) →
      ‖∏ t : Fin k, entryValue (fun e => x e ω) (entryIndex (w t.castSucc) (w t.succ))‖
        ≤ |q| ^ k := by
    intro ω hω
    rw [Real.norm_eq_abs, Finset.abs_prod]
    calc ∏ t : Fin k, |entryValue (fun e => x e ω) (entryIndex (w t.castSucc) (w t.succ))|
        ≤ ∏ _t : Fin k, |q| :=
          Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
            (fun t _ => abs_entryValue_le _ q hω _)
      _ = |q| ^ k := by simp
  have hall : ∀ᵐ ω ∂μ, ∀ e, |x e ω| ≤ q := ae_all_iff.mpr hb
  exact hall.mono hbd

/-- For bounded measurable entries on a finite measure space, the expected trace power
is the sum of expected products over closed walks. -/
theorem integral_trace_pow_eq_sum_closedWalks [IsFiniteMeasure μ] (x : n × p → Ω → ℝ)
    (hmeas : ∀ e, Measurable (x e)) (q : ℝ) (hb : ∀ e, ∀ᵐ ω ∂μ, |x e ω| ≤ q) (k : ℕ) :
    ∫ ω, Matrix.trace (dilation (realSample fun e => x e ω) ^ k) ∂μ
      = ∑ w ∈ closedWalks n p k, ∫ ω, walkProd (dilation (realSample fun e => x e ω)) w ∂μ := by
  simp_rw [trace_pow_eq_sum_closedWalks, closedWalks, ← Finset.sum_filter]
  exact integral_finsetSum _ fun w _ => integrable_walkProd x hmeas q hb w

/-- The trace moment itself is integrable. -/
theorem integrable_trace_pow [IsFiniteMeasure μ] (x : n × p → Ω → ℝ)
    (hmeas : ∀ e, Measurable (x e)) (q : ℝ) (hb : ∀ e, ∀ᵐ ω ∂μ, |x e ω| ≤ q) (k : ℕ) :
    Integrable (fun ω => Matrix.trace (dilation (realSample fun e => x e ω) ^ k)) μ := by
  simp_rw [trace_pow_eq_sum_closedWalks, ← Finset.sum_filter]
  exact integrable_finsetSum _ fun w _ => integrable_walkProd x hmeas q hb w

/-- For independent measurable centred bounded entries on a finite measure space,
the expected trace power is the sum of expected products over surviving walks. -/
theorem integral_trace_pow_eq_sum_surviving [IsFiniteMeasure μ] (x : n × p → Ω → ℝ)
    (hind : iIndepFun x μ) (hmeas : ∀ e, Measurable (x e)) (hcent : ∀ e, ∫ ω, x e ω ∂μ = 0)
    (q : ℝ) (hb : ∀ e, ∀ᵐ ω ∂μ, |x e ω| ≤ q) (k : ℕ) :
    ∫ ω, Matrix.trace (dilation (realSample fun e => x e ω) ^ k) ∂μ
      = ∑ w ∈ survivingWalks n p k,
          ∫ ω, walkProd (dilation (realSample fun e => x e ω)) w ∂μ := by
  rw [integral_trace_pow_eq_sum_closedWalks x hmeas q hb k, survivingWalks, closedWalks,
    Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h0 : w 0 = w (Fin.last k)
  · rw [if_pos h0]
    by_cases hs : Survives w
    · rw [if_pos hs]
    · rw [if_neg hs]
      simp only [Survives, not_and, not_forall, not_not] at hs
      by_cases hc : ∀ t : Fin k, Crosses (w t.castSucc) (w t.succ)
      · obtain ⟨e, he⟩ := hs h0 hc
        exact integral_walkProd_dilation_eq_zero_of_singleton x hind hmeas hcent w e he
      · push Not at hc
        simp_rw [walkProd_dilation_eq_zero_of_not_crosses _ w hc]
        simp
  · rw [if_neg h0, if_neg (fun hs => h0 hs.1)]

end Integrability

section EvenMoments

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The even trace moment of a Hermitian random matrix integrates as the real
`E frobSq (H^m)`, cast to `ℂ`. No integrability is used. -/
theorem integral_trace_even_pow_eq_frobSq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Ω → Matrix ι ι ℂ) (hH : ∀ ω, (H ω).IsHermitian) (m : ℕ) :
    ∫ ω, Matrix.trace (H ω ^ (2 * m)) ∂μ
      = ((∫ ω, AnisotropicLocalLaws.Frobenius.frobSq (H ω ^ m) ∂μ : ℝ) : ℂ) := by
  simp_rw [AnisotropicLocalLaws.NormTail.trace_even_pow_eq_frobSq _ (hH _)]
  exact integral_complex_ofReal

/-- The real part of the expected even trace power of a Hermitian random matrix
is nonnegative. -/
theorem integral_trace_even_pow_re_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Ω → Matrix ι ι ℂ) (hH : ∀ ω, (H ω).IsHermitian) (m : ℕ) :
    0 ≤ (∫ ω, Matrix.trace (H ω ^ (2 * m)) ∂μ).re := by
  rw [integral_trace_even_pow_eq_frobSq H hH m, Complex.ofReal_re]
  exact integral_nonneg fun ω => AnisotropicLocalLaws.Frobenius.frobSq_nonneg _

/-- `0 ≤ E Tr H_X^{2m}` for the dilation of a real sample. -/
theorem integral_trace_dilation_even_pow_re_nonneg {n p : Type*} [Fintype n] [Fintype p]
    [DecidableEq n] [DecidableEq p] (x : n × p → Ω → ℝ) (m : ℕ) :
    0 ≤ (∫ ω, Matrix.trace (dilation (realSample fun e => x e ω) ^ (2 * m)) ∂μ).re :=
  integral_trace_even_pow_re_nonneg _ (fun _ => dilation_isHermitian _) m

end EvenMoments

section WeightBound

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Independent measurable entries bounded by q with second moments at most 1/N give
`|E ∏ g(lab t)| ≤ (1/N)^e q^{k-2e}` if every used label occurs at least twice,
where e is the number of used labels. -/
theorem abs_integral_prod_labels_le {E : Type*} [Fintype E] [DecidableEq E]
    [IsProbabilityMeasure μ] (g : E → Ω → ℝ) (hind : iIndepFun g μ)
    (hmeas : ∀ e, Measurable (g e)) (q N : ℝ) (hb : ∀ e, ∀ᵐ ω ∂μ, |g e ω| ≤ q)
    (hv : ∀ e, ∫ ω, g e ω ^ 2 ∂μ ≤ 1 / N) {k : ℕ} (lab : Fin k → E)
    (h1 : ∀ e, (Finset.univ.filter fun t => lab t = e).card ≠ 1) :
    |∫ ω, ∏ t, g (lab t) ω ∂μ|
      ≤ (1 / N) ^ (Finset.univ.filter fun e =>
            (Finset.univ.filter fun t => lab t = e).card ≠ 0).card
        * q ^ (k - 2 * (Finset.univ.filter fun e =>
            (Finset.univ.filter fun t => lab t = e).card ≠ 0).card) := by
  set m : E → ℕ := fun e => (Finset.univ.filter fun t => lab t = e).card with hm
  set S : Finset E := Finset.univ.filter fun e => m e ≠ 0 with hS
  rw [integral_prod_labels_eq_prod_moments g hind hmeas lab, Finset.abs_prod]
  have hfac : ∀ e, |∫ ω, g e ω ^ m e ∂μ| ≤ if m e = 0 then 1 else (1 / N) * q ^ (m e - 2) := by
    intro e
    split_ifs with h
    · rw [h]
      simp
    · have h2 : 2 ≤ m e := by
        have := h1 e
        change m e ≠ 1 at this
        omega
      calc |∫ ω, g e ω ^ m e ∂μ| ≤ ∫ ω, |g e ω ^ m e| ∂μ := abs_integral_le_integral_abs
        _ = ∫ ω, |g e ω| ^ m e ∂μ := by simp_rw [abs_pow]
        _ ≤ (1 / N) * q ^ (m e - 2) :=
          AnisotropicLocalLaws.SupportMoments.abs_moment_le_of_variance_le μ (g e)
            (hmeas e).aestronglyMeasurable q N (hb e) (m e) h2 (hv e)
  have htot : ∑ e ∈ S, m e = k := by
    rw [hS, Finset.sum_filter_ne_zero]
    rw [← Finset.card_eq_sum_card_fiberwise (f := lab) (fun _ _ => Finset.mem_univ _)]
    simp
  have hadd : ∑ e ∈ S, (m e - 2) + 2 * S.card = ∑ e ∈ S, m e := by
    rw [Finset.card_eq_sum_ones, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e he => ?_
    have hne : m e ≠ 0 := (Finset.mem_filter.mp he).2
    have := h1 e
    change m e ≠ 1 at this
    omega
  have hsum : ∑ e ∈ S, (m e - 2) = k - 2 * S.card := by omega
  calc ∏ e, |∫ ω, g e ω ^ m e ∂μ|
      ≤ ∏ e, (if m e = 0 then 1 else (1 / N) * q ^ (m e - 2)) :=
        Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun e _ => hfac e)
    _ = ∏ e ∈ S, (1 / N) * q ^ (m e - 2) := by
        rw [hS, Finset.prod_filter]
        refine Finset.prod_congr rfl fun e _ => ?_
        by_cases h : m e = 0 <;> simp [h]
    _ = (1 / N) ^ S.card * q ^ (∑ e ∈ S, (m e - 2)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum]
    _ = (1 / N) ^ S.card * q ^ (k - 2 * S.card) := by rw [hsum]

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]

/-- For independent measurable entries bounded by q with second moments at most 1/N,
a walk crossing blocks with no singly used entry has expected product of norm
at most `(1/N)^e q^{k-2e}`, where e counts its distinct entries. -/
theorem norm_integral_walkProd_le [IsProbabilityMeasure μ] (x : n × p → Ω → ℝ)
    (hind : iIndepFun x μ) (hmeas : ∀ e, Measurable (x e)) (q N : ℝ)
    (hb : ∀ e, ∀ᵐ ω ∂μ, |x e ω| ≤ q) (hv : ∀ e, ∫ ω, x e ω ^ 2 ∂μ ≤ 1 / N) {k : ℕ}
    (w : Fin (k + 1) → p ⊕ n) (hc : ∀ t : Fin k, Crosses (w t.castSucc) (w t.succ))
    (h1 : ∀ e, edgeCount w e ≠ 1) :
    ‖∫ ω, walkProd (dilation (realSample fun e => x e ω)) w ∂μ‖
      ≤ (1 / N) ^ (edges w).card * q ^ (k - 2 * (edges w).card) := by
  have hsome : ∀ t : Fin k, (entryIndex (w t.castSucc) (w t.succ)).isSome := fun t =>
    Option.isSome_iff_ne_none.mpr ((entryIndex_ne_none_iff _ _).mpr (hc t))
  let lab : Fin k → n × p := fun t => (entryIndex (w t.castSucc) (w t.succ)).get (hsome t)
  have hlab : ∀ t, entryIndex (w t.castSucc) (w t.succ) = some (lab t) := fun t =>
    (Option.some_get (hsome t)).symm
  have hcount : ∀ e, (Finset.univ.filter fun t => lab t = e)
      = Finset.univ.filter fun t => entryIndex (w t.castSucc) (w t.succ) = some e := by
    intro e
    ext t
    simp [hlab t]
  have hval : ∀ ω t, entryValue (fun e => x e ω) (entryIndex (w t.castSucc) (w t.succ))
      = x (lab t) ω := by
    intro ω t
    rw [hlab t]
    rfl
  simp_rw [walkProd_dilation_realSample]
  rw [integral_complex_ofReal, Complex.norm_real, Real.norm_eq_abs]
  simp_rw [hval]
  have key := abs_integral_prod_labels_le x hind hmeas q N hb hv lab
    (fun e => by rw [hcount]; exact h1 e)
  have hS : (Finset.univ.filter fun e =>
      (Finset.univ.filter fun t => lab t = e).card ≠ 0) = edges w := by
    simp only [hcount]
    rfl
  rwa [hS] at key

/-- For independent measurable centred bounded entries with second moments at most 1/N,
the norm of the expected trace power is at most the sum of
`(1/N)^{e(w)} q^{k-2e(w)}` over surviving walks. -/
theorem norm_integral_trace_pow_le [IsProbabilityMeasure μ] (x : n × p → Ω → ℝ)
    (hind : iIndepFun x μ) (hmeas : ∀ e, Measurable (x e)) (hcent : ∀ e, ∫ ω, x e ω ∂μ = 0)
    (q N : ℝ) (hb : ∀ e, ∀ᵐ ω ∂μ, |x e ω| ≤ q) (hv : ∀ e, ∫ ω, x e ω ^ 2 ∂μ ≤ 1 / N)
    (k : ℕ) :
    ‖∫ ω, Matrix.trace (dilation (realSample fun e => x e ω) ^ k) ∂μ‖
      ≤ ∑ w ∈ survivingWalks n p k,
          (1 / N) ^ (edges w).card * q ^ (k - 2 * (edges w).card) := by
  rw [integral_trace_pow_eq_sum_surviving x hind hmeas hcent q hb k]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w hw => ?_)
  have hw' := (Finset.mem_filter.mp hw).2
  exact norm_integral_walkProd_le x hind hmeas q N hb hv w hw'.2.1 hw'.2.2

end WeightBound

end AnisotropicLocalLaws.WalkTraceExpectation
