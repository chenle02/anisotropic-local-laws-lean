import AnisotropicLocalLaws.SampleNorm.WalkCount
import AnisotropicLocalLaws.Truncation.Matrix

/-! # Norm bounds for independent bounded entries

`coord_indep_map` preserves coordinate independence under the joint distribution.
`iid_norm_whp` gives a high probability operator norm bound for independent centred entries
with polynomially decaying support and bounded aspect ratio.
`trunc_norm` applies this estimate to truncated entries under the standing entry assumptions.
-/

open MeasureTheory Filter Finset ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section Law
variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Under the joint law of independent variables, the coordinates are independent. -/
theorem coord_indep_map {f : ι → Ω → ℝ} (hf : ∀ i, Measurable (f i)) (h : iIndepFun f P) :
    iIndepFun (fun i (r : ι → ℝ) => r i) (P.map fun ω i => f i ω) := by
  have hm : Measurable fun ω i => f i ω := measurable_pi_iff.mpr hf
  have : IsProbabilityMeasure (P.map fun ω i => f i ω) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  rw [iIndepFun_iff_map_fun_eq_pi_map fun i => (measurable_pi_apply i).aemeasurable]
  have h1 := (iIndepFun_iff_map_fun_eq_pi_map fun i => (hf i).aemeasurable).mp h
  have h2 : ∀ i, (P.map fun ω i => f i ω).map (fun r : ι → ℝ => r i) = P.map (f i) := fun i => by
    rw [Measure.map_map (measurable_pi_apply i) hm]; rfl
  simp_rw [h2]
  rw [← h1]
  exact Measure.map_id

end Law

section Rand
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {p : ℕ → ℕ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χ : ℕ → ℝ} {C4 cχ ε : ℝ}

/-- **`‖Z‖ ≤ K` with high probability**, for `K > 2√(1 + K₀)`, `p ≤ K₀n`, and entries that are
for large `n` independent, centred, of variance `1/n` and at most `n^{-φ}` in absolute value.
Identical distribution is not used. -/
theorem iid_norm_whp {φ K₀ K C4' : ℝ} (hφ : 0 < φ) (hK₀ : 0 ≤ K₀) (hK : 2 * √(1 + K₀) < K)
    (hp : ∀ n : ℕ, (p n : ℝ) ≤ K₀ * n)
    (hent : ∀ᶠ n : ℕ in atTop, (∀ a b, NormalizedEntry (μ n) (fun ω => Z n ω a b) n C4') ∧
      iIndepFun (fun (q : Fin n × Fin (p n)) ω => Z n ω q.1 q.2) (μ n) ∧
      ∀ a b, ∀ᵐ ω ∂(μ n), |Z n ω a b| ≤ (n : ℝ) ^ (-φ)) :
    WHP μ fun n => {ω | ‖(Z n ω).map Complex.ofReal‖ ≤ K} := by
  intro D hD
  have hC : 1 ≤ 1 + K₀ := by linarith
  filter_upwards [NormBound.sample_norm_tail_eventually hφ hC hK hD, hent,
    eventually_ge_atTop 1] with n h1 h2 hn
  obtain ⟨he, hi, hb⟩ := h2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hK0 : 0 ≤ K := (mul_nonneg two_pos.le (Real.sqrt_nonneg _)).trans hK.le
  rcases Nat.eq_zero_or_pos (p n) with hp0 | hp0
  · have : ({ω | ‖(Z n ω).map Complex.ofReal‖ ≤ K} : Set (Ω n)) = Set.univ := by
      refine Set.eq_univ_of_forall fun ω => ?_
      have h := norm_le_card (Z n ω) fun a b => absurd b.2 (by omega)
      have h0 : (Fintype.card (Fin (p n)) : ℝ) = 0 := by rw [Fintype.card_fin, hp0, Nat.cast_zero]
      exact (h.trans (by rw [h0, mul_zero])).trans hK0
    rw [this, Set.compl_univ, measureReal_empty]
    exact Real.rpow_nonneg hn0.le _
  · let F : Ω n → (Fin n × Fin (p n) → ℝ) := fun ω q => Z n ω q.1 q.2
    have hF : Measurable F := measurable_pi_iff.mpr fun q => (he q.1 q.2).meas
    have hPr : IsProbabilityMeasure ((μ n).map F) :=
      (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance
    have hmod : NormBound.SampleModel ((μ n).map F)
        (fun (e : Fin n × Fin (p n)) r => r e) n ((n : ℝ) ^ (-φ)) φ (1 + K₀) := by
      refine ⟨fun e => measurable_pi_apply e, fun e => ?_, fun e => ?_, fun e => ?_,
        coord_indep_map (f := fun (q : Fin n × Fin (p n)) ω => Z n ω q.1 q.2)
          (fun q => (he q.1 q.2).meas) hi, ⟨(⟨0, hn⟩, ⟨0, hp0⟩)⟩, hφ, le_rfl, ?_, hC⟩
      · rw [integral_map hF.aemeasurable (measurable_pi_apply e).aestronglyMeasurable]
        exact (he e.1 e.2).mean
      · rw [integral_map hF.aemeasurable
          ((measurable_pi_apply e).pow_const 2).aestronglyMeasurable, one_div]
        exact (he e.1 e.2).var
      · have hs : MeasurableSet {r : Fin n × Fin (p n) → ℝ | |r e| ≤ (n : ℝ) ^ (-φ)} :=
          measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply e))
            measurable_const
        exact (ae_map_iff hF.aemeasurable hs).mpr (hb e.1 e.2)
      · rw [Fintype.card_fin, Fintype.card_fin, div_le_iff₀ hn0]
        push_cast
        linarith [hp n]
    have h3 := h1 _ (Fin n) (Fin (p n)) ((μ n).map F) _ _ hmod (WalkCount.walk_count_bound _)
    have e : ({ω | ‖(Z n ω).map Complex.ofReal‖ ≤ K} : Set (Ω n))ᶜ =
        F ⁻¹' {r | K < ‖WalkExpansion.realSample fun e => r e‖} := by
      ext ω
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, Set.mem_preimage]
      rfl
    rw [e]
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_map_apply hF.aemeasurable _)).trans
      h3

/-- **`‖Z̃‖ ≤ K` with high probability** for the truncated matrix, for every fixed
`K > 2√(1 + K₀)`, `p ≤ K₀n`. -/
theorem trunc_norm (H : ∀ n, IidEntries (μ n) n (p n) (Z n) C4) (S : EntryTailControl μ p Z χ cχ) (hε : 0 < ε)
    (hε2 : ε < cχ / 2) {K₀ K : ℝ} (hK₀ : 0 ≤ K₀) (hK : 2 * √(1 + K₀) < K)
    (hp : ∀ n : ℕ, (p n : ℝ) ≤ K₀ * n) :
    WHP μ fun n => {ω | ‖(truncZ μ Z χ ε n ω).map Complex.ofReal‖ ≤ K} := by
  refine iid_norm_whp (C4' := 16 * C4) (φ := cχ / 2) (by linarith) hK₀ hK hp ?_
  filter_upwards [as_support_i H S hε hε2] with n h
  exact ⟨h.1.entry, h.1.indep, fun a b => Eventually.of_forall fun ω =>
    (h.2.1 ω a b).trans h.2.2.2⟩

end Rand

end AnisotropicLocalLaws
