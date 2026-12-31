import AnisotropicLocalLaws.Truncation.Entries

/-! # A bounded four-moment partner for one entry

`IsPartner` describes a probability law with bounded support and four prescribed moments.
`NormalizedEntry.exists_partner` constructs such a law from the entry moment assumptions.
-/


open MeasureTheory Filter Finset ProbabilityTheory
open scoped BigOperators

namespace AnisotropicLocalLaws

/-- `ν` is a probability law on `[-c, c]` with the first four moments of `ρ`. -/
structure IsPartner (ρ ν : Measure ℝ) (c : ℝ) : Prop where
  prob : IsProbabilityMeasure ν
  bdd : ∀ᵐ x ∂ν, |x| ≤ c
  mom : ∀ k : ℕ, 1 ≤ k → k ≤ 4 → ∫ x, x ^ k ∂ν = ∫ x, x ^ k ∂ρ

section One
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → ℝ}
  {n : ℕ} {χ : ℕ → ℝ} {C4 : ℝ}

/-- The entry moment assumptions give a partner law supported in
`[-2*√(C4/n), 2*√(C4/n)]` with the same first four moments. -/
theorem NormalizedEntry.exists_partner (H : NormalizedEntry P ξ n C4) (hn : 1 ≤ n) :
    ∃ ν, IsPartner (P.map ξ) ν (2 * √(C4 / n)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨p, Y, hY, hb, hmom⟩ := normalized_four_moment_partner P ξ
    H.meas.aestronglyMeasurable H.int4 n C4 hn0 H.mean (by rw [H.var, one_div]) H.fourth
  refine ⟨p.toMeasure.map Y,
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance, ?_,
    fun k h1 h4 => ?_⟩
  · rw [ae_map_iff hY.aemeasurable (measurableSet_le continuous_abs.measurable measurable_const)]
    exact Eventually.of_forall hb
  · rw [integral_map hY.aemeasurable (by fun_prop),
      integral_map H.meas.aemeasurable (by fun_prop)]
    exact hmom k h1 h4

end One

end AnisotropicLocalLaws
