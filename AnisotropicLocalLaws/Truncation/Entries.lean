import AnisotropicLocalLaws.SampleNorm.WalkShapeCount
import AnisotropicLocalLaws.Truncation.Matrix

/-! # Enlarged probability spaces and entry laws

`NormalizedEntry.comp_mp` and `indep_comp_mp` preserve entry moments and independence
under measure-preserving maps. `signE_C1` supplies a normalized fair-sign example.
`ExtΩ` and the product measure add independent coins to the original probability space.
The final result combines entry moments with a pointwise support bound.
-/

open MeasureTheory Filter Finset ProbabilityTheory
open scoped BigOperators

namespace AnisotropicLocalLaws

section Transport
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
  {g : Ω' → Ω}

theorem NormalizedEntry.comp_mp {ξ : Ω → ℝ} {n : ℕ} {C4 : ℝ} (H : NormalizedEntry P ξ n C4)
    (hg : MeasurePreserving g Q P) : NormalizedEntry Q (fun ω => ξ (g ω)) n C4 := by
  have hi : ∀ k : ℕ, ∫ ω, ξ (g ω) ^ k ∂Q = ∫ ω, ξ ω ^ k ∂P := fun k => by
    rw [← hg.map_eq, integral_map hg.measurable.aemeasurable
      (H.meas.pow_const k).aestronglyMeasurable]
  refine ⟨H.meas.comp hg.measurable, hg.integrable_comp_of_integrable H.int4, ?_, ?_, ?_⟩
  · have h := hi 1
    simp only [pow_one] at h
    rw [h]; exact H.mean
  · rw [hi 2]; exact H.var
  · rw [hi 4]; exact H.fourth

theorem indep_comp_mp {ι : Type*} [Fintype ι] [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f : ι → Ω → ℝ} (hf : ∀ i, Measurable (f i)) (h : iIndepFun f P)
    (hg : MeasurePreserving g Q P) : iIndepFun (fun i ω => f i (g ω)) Q := by
  refine (iIndepFun_iff_map_fun_eq_pi_map (f := fun i ω => f i (g ω))
    fun i => ((hf i).comp hg.measurable).aemeasurable).mpr ?_
  have h1 := (iIndepFun_iff_map_fun_eq_pi_map fun i => (hf i).aemeasurable).mp h
  have hm : Measurable fun ω i => f i ω := measurable_pi_iff.mpr hf
  have e : ∀ i, Q.map (fun ω => f i (g ω)) = P.map (f i) := fun i => by
    rw [← hg.map_eq, Measure.map_map (hf i) hg.measurable]; rfl
  simp_rw [e]
  rw [← h1, ← hg.map_eq, Measure.map_map hm hg.measurable]
  rfl

end Transport

/-- `± r`. -/
def signE (r : ℝ) (b : Bool) : ℝ := if b then r else -r

/-- A normalized fair sign is centered, has variance 1/n, and satisfies the fourth
moment bound with any constant at least one. -/
theorem signE_C1 {n : ℕ} {C4 : ℝ} (hn : 1 ≤ n) (hC : 1 ≤ C4) :
    NormalizedEntry WalkShapeCount.coin (signE ((n : ℝ) ^ (-(1 / 2) : ℝ))) n C4 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : ((n : ℝ) ^ (-(1 / 2) : ℝ)) ^ 2 = (n : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_neg_one]; norm_num
  refine ⟨measurable_from_top, Integrable.of_finite, ?_, ?_, ?_⟩
  · rw [WalkShapeCount.integral_coin]; simp [signE]
  · rw [WalkShapeCount.integral_coin]
    simp only [signE, ite_true, Bool.false_eq_true, ite_false, neg_sq, h2]; ring
  · rw [WalkShapeCount.integral_coin]
    have h4 : ((n : ℝ) ^ (-(1 / 2) : ℝ)) ^ 4 = 1 / (n : ℝ) ^ 2 := by
      rw [show 4 = 2 * 2 by norm_num, pow_mul, h2, inv_pow, one_div]
    have e : (-(n : ℝ) ^ (-(1 / 2) : ℝ)) ^ 4 = ((n : ℝ) ^ (-(1 / 2) : ℝ)) ^ 4 := by ring
    simp only [signE, ite_true, Bool.false_eq_true, ite_false, e, h4]
    have : 1 / (n : ℝ) ^ 2 ≤ C4 / (n : ℝ) ^ 2 := by gcongr
    linarith

section Ext
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- The enlarged spaces: the original one and one fair coin for each entry. -/
abbrev ExtΩ (Ω : ℕ → Type*) (p : ℕ → ℕ) (n : ℕ) := Ω n × (Sx p n → Bool)

/-- The product measure on the enlarged space. -/
noncomputable def extMu (μ : ∀ n, Measure (Ω n)) (p : ℕ → ℕ) (n : ℕ) : Measure (ExtΩ Ω p n) :=
  (μ n).prod (Measure.pi fun _ : Sx p n => WalkShapeCount.coin)

variable {μ : ∀ n, Measure (Ω n)} {p : ℕ → ℕ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χ : ℕ → ℝ} {C4 cχ ε : ℝ}

instance extMu_isProbabilityMeasure [∀ n, IsProbabilityMeasure (μ n)] (n : ℕ) : IsProbabilityMeasure (extMu μ p n) := by
  unfold extMu; infer_instance

/-- Entrywise facts give the library's `EntryLaw`. -/
theorem NormalizedEntry.law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Ω → ℝ} {n : ℕ} {c C : ℝ}
    (H : NormalizedEntry P ξ n C) (hb : ∀ ω, |ξ ω| ≤ c) : EntryLaw P ξ n c C :=
  ⟨H.meas.aestronglyMeasurable, hb, H.mean, H.var, H.fourth⟩

variable [∀ n, IsProbabilityMeasure (μ n)]

end Ext

end AnisotropicLocalLaws
