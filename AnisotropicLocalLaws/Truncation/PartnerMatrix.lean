import AnisotropicLocalLaws.Truncation.BoundedLaw

/-! # Bounded matrices matching four moments

`entry_partner` constructs a law on three points matching four moments of one entry.
`partner_matrix` builds an independent identically distributed matrix whose entries
are bounded at scale n⁻¹ᐟ² and eventually match the first four moments of the given matrix.
Matching four moments by a bounded matrix is a step of Lee and Yin (2014); the three-point law
used here is constructed in this library.
-/

open MeasureTheory Filter Finset ProbabilityTheory
open scoped BigOperators

universe u

namespace AnisotropicLocalLaws

/-- **One entry**: a law on three points with the first four moments of `ξ`, bounded by
`2 √C₄ n^{-1/2}`. -/
theorem entry_partner {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Ω → ℝ} {n : ℕ} {C4 : ℝ} (hn : 1 ≤ n) (H : NormalizedEntry P ξ n C4) :
    ∃ q : PMF (Fin 3), ∃ v : Fin 3 → ℝ, (∀ i, |v i| ≤ 2 * √C4 * (n : ℝ) ^ (-(1 / 2 : ℝ))) ∧
      ∀ k ∈ Finset.Icc 1 4, ∫ i, v i ^ k ∂q.toMeasure = ∫ ω, ξ ω ^ k ∂P := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn0
  have hs2 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn0.le
  have hs4 : √(n : ℝ) ^ 4 = (n : ℝ) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hs2]
  have hsc : ∀ k : ℕ, ∫ ω, (√(n : ℝ) * ξ ω) ^ k ∂P = √(n : ℝ) ^ k * ∫ ω, ξ ω ^ k ∂P := fun k => by
    simp only [mul_pow]; exact integral_const_mul _ _
  obtain ⟨q, w, -, hb, h1, h2, h3, h4⟩ := compact_four_moment_partner P (fun ω => √(n : ℝ) * ξ ω)
    (H.meas.const_mul _).aestronglyMeasurable
    (by simpa only [mul_pow] using H.int4.const_mul (√(n : ℝ) ^ 4))
    (by rw [integral_const_mul, H.mean, mul_zero])
    (by rw [hsc 2, H.var, hs2, mul_inv_cancel₀ hn0.ne']) C4
    (by
      rw [hsc 4, hs4]
      calc (n : ℝ) ^ 2 * ∫ ω, ξ ω ^ 4 ∂P ≤ (n : ℝ) ^ 2 * (C4 / (n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left H.fourth (by positivity)
        _ = C4 := by field_simp)
  have hrp : (n : ℝ) ^ (-(1 / 2 : ℝ)) = (√(n : ℝ))⁻¹ := by
    rw [Real.rpow_neg hn0.le, ← Real.sqrt_eq_rpow]
  refine ⟨q, fun i => w i * (√(n : ℝ))⁻¹, fun i => ?_, fun k hk => ?_⟩
  · rw [hrp, abs_mul, abs_of_pos (inv_pos.mpr hs)]
    exact mul_le_mul_of_nonneg_right (hb i) (inv_pos.mpr hs).le
  · have key : ∫ i, w i ^ k ∂q.toMeasure = √(n : ℝ) ^ k * ∫ ω, ξ ω ^ k ∂P := by
      rw [← hsc k]
      obtain ⟨hk1, hk4⟩ := Finset.mem_Icc.mp hk
      interval_cases k
      · simpa only [pow_one] using h1
      · exact h2
      · exact h3
      · exact h4
    simp only [mul_pow]
    rw [integral_mul_const, key, inv_pow]
    field_simp

variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {p : ℕ → ℕ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ} {χ : ℕ → ℝ} {C4 c : ℝ}

/-- An eventually bounded-entry matrix has a partner satisfying the entry assumptions
with support `max(1, 2√C4) n⁻¹ᐟ²`, whose first four entry moments agree eventually. -/
theorem partner_matrix (H : SuppEv μ p Z χ C4 c) :
    ∃ (μ' : ∀ n, Measure (Sx p n → Fin 3)) (_ : ∀ n, IsProbabilityMeasure (μ' n))
      (Zm : ∀ n, (Sx p n → Fin 3) → Matrix (Fin n) (Fin (p n)) ℝ),
      SuppEv μ' p Zm (fun n => max 1 (2 * √C4) * (n : ℝ) ^ (-(1 / 2 : ℝ))) C4 (1 / 4) ∧
      ∀ᶠ n : ℕ in atTop, ∀ a b, ∀ k ∈ Finset.Icc 1 4,
        ∫ ω, Zm n ω a b ^ k ∂(μ' n) = ∫ ω, Z n ω a b ^ k ∂(μ n) := by
  have hex : ∀ n, ∃ q : PMF (Fin 3), ∃ v : Fin 3 → ℝ, 1 ≤ n → IidEntries (μ n) n (p n) (Z n) C4 →
      ∀ a b, (∀ i, |v i| ≤ 2 * √C4 * (n : ℝ) ^ (-(1 / 2 : ℝ))) ∧
        ∀ k ∈ Finset.Icc 1 4, ∫ i, v i ^ k ∂q.toMeasure = ∫ ω, Z n ω a b ^ k ∂(μ n) := fun n => by
    by_cases h : 1 ≤ n ∧ IidEntries (μ n) n (p n) (Z n) C4 ∧ Nonempty (Sx p n)
    · obtain ⟨hn, hC, ⟨s⟩⟩ := h
      obtain ⟨q, v, h1, h2⟩ := entry_partner hn (hC.entry s.1 s.2)
      refine ⟨q, v, fun _ _ a b => ⟨h1, fun k hk => (h2 k hk).trans ?_⟩⟩
      exact ((hC.ident s (a, b)).comp (measurable_id.pow_const k)).integral_eq
    · exact ⟨PMF.pure 0, 0, fun hn hC a b => absurd ⟨hn, hC, ⟨(a, b)⟩⟩ h⟩
  choose q v hqv using hex
  have hmp : ∀ n (s : Sx p n), MeasurePreserving (fun ω : Sx p n → Fin 3 => ω s)
      (Measure.pi fun _ : Sx p n => (q n).toMeasure) (q n).toMeasure := fun n s =>
    measurePreserving_eval (fun _ : Sx p n => (q n).toMeasure) s
  have hv : ∀ n, Measurable (v n) := fun n => measurable_of_finite _
  have hint : ∀ n (s : Sx p n) (k : ℕ), ∫ ω : Sx p n → Fin 3, v n (ω s) ^ k
      ∂(Measure.pi fun _ : Sx p n => (q n).toMeasure) = ∫ i, v n i ^ k ∂(q n).toMeasure :=
    fun n s k => by
      have h := integral_map (μ := Measure.pi fun _ : Sx p n => (q n).toMeasure)
        (hmp n s).measurable.aemeasurable (f := fun i => v n i ^ k)
        ((hv n).pow_const k).aestronglyMeasurable
      rw [(hmp n s).map_eq] at h
      exact h.symm
  have hmeas : ∀ n (s : Sx p n), Measurable fun ω : Sx p n → Fin 3 => v n (ω s) := fun n s =>
    (hv n).comp (measurable_pi_apply s)
  refine ⟨fun n => Measure.pi fun _ : Sx p n => (q n).toMeasure, fun n => inferInstance,
    fun n ω => Matrix.of fun a b => v n (ω (a, b)), ⟨H.C4_nonneg, by norm_num,
    fun n a b => hmeas n (a, b), ?_⟩, ?_⟩
  · filter_upwards [H.ev, eventually_ge_atTop 1,
      eventually_le_rpow (max 1 (2 * √C4)) (show (0 : ℝ) < 1 / 4 by norm_num)] with n h hn h4
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hr := Real.rpow_nonneg hn0.le (-(1 / 2 : ℝ))
    have hQ := hqv n hn h.1
    have hb : ∀ (s : Sx p n) i, |v n i| ≤ max 1 (2 * √C4) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := fun s i =>
      ((hQ s.1 s.2).1 i).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hr)
    have hm : ∀ (s : Sx p n), ∀ k ∈ Finset.Icc 1 4, ∫ ω : Sx p n → Fin 3, v n (ω s) ^ k
        ∂(Measure.pi fun _ : Sx p n => (q n).toMeasure) = ∫ ω, Z n ω s.1 s.2 ^ k ∂(μ n) :=
      fun s k hk => (hint n s k).trans ((hQ s.1 s.2).2 k hk)
    refine ⟨⟨fun a b => ⟨hmeas n (a, b), ?_, ?_, ?_, ?_⟩, ?_, fun s s' => ?_⟩,
      fun ω a b => hb (a, b) _, le_mul_of_one_le_left hr (le_max_left _ _), ?_⟩
    · exact Integrable.of_bound ((hmeas n (a, b)).pow_const 4).aestronglyMeasurable
        ((max 1 (2 * √C4) * (n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 4) (Eventually.of_forall fun ω => by
          rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hb (a, b) _) 4)
    · have := hm (a, b) 1 (by simp)
      simp only [pow_one] at this
      exact this.trans (h.1.entry a b).mean
    · exact (hm (a, b) 2 (by simp)).trans (h.1.entry a b).var
    · exact (hm (a, b) 4 (by simp)).trans_le (h.1.entry a b).fourth
    · exact iIndepFun_pi (X := fun _ : Sx p n => v n) fun _ => (hv n).aemeasurable
    · refine ⟨(hmeas n s).aemeasurable, (hmeas n s').aemeasurable, ?_⟩
      have e : ∀ t : Sx p n, Measure.map (fun ω : Sx p n → Fin 3 => v n (ω t))
          (Measure.pi fun _ : Sx p n => (q n).toMeasure) = Measure.map (v n) (q n).toMeasure :=
        fun t => by
          have h := Measure.map_map (μ := Measure.pi fun _ : Sx p n => (q n).toMeasure) (hv n)
            (hmp n t).measurable
          rw [(hmp n t).map_eq] at h
          exact h.symm
      exact (e s).trans (e s').symm
    · calc max 1 (2 * √C4) * (n : ℝ) ^ (-(1 / 2 : ℝ))
          ≤ (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_right h4 hr
        _ = (n : ℝ) ^ (-(1 / 4 : ℝ)) := by rw [← Real.rpow_add hn0]; norm_num
  · filter_upwards [H.ev, eventually_ge_atTop 1] with n h hn a b k hk
    exact (hint n (a, b) k).trans ((hqv n hn h.1 a b).2 k hk)

end AnisotropicLocalLaws
