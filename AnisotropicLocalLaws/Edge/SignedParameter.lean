import AnisotropicLocalLaws.Edge.InternalCubic

/-! # Energy parametrization for the signed model

`gapEnergy_strictMonoOn` proves strict monotonicity up to the explicit parameter endpoint.
`gapEnergy_end` computes the corresponding support endpoint.
`gapEnergy_surj` obtains a positive interior parameter for every energy between zero
and that endpoint.
-/

open Set
open scoped Topology

namespace AnisotropicLocalLaws

noncomputable def gapParamEnd : ℝ := √3 / 2
noncomputable def gapSupportEnd : ℝ := 3 * √3 / 2

theorem gapParamEnd_facts : 0 < gapParamEnd ∧ gapParamEnd ^ 2 = 3 / 4 ∧ gapParamEnd < 1 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hp := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)
  dsimp [gapParamEnd]
  constructor
  · positivity
  constructor <;> nlinarith

theorem gapSupportEnd_gt_one : 1 < gapSupportEnd := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hp := Real.sqrt_nonneg (3 : ℝ)
  dsimp [gapSupportEnd]
  nlinarith

theorem gapEnergy_end : gapEnergy gapParamEnd = gapSupportEnd := by
  unfold gapEnergy
  rw [gapParamEnd_facts.2.1]
  have hc : gapParamEnd ^ 3 = gapParamEnd * (3 / 4) := by
    rw [pow_succ, gapParamEnd_facts.2.1]
    ring
  rw [hc]
  dsimp [gapParamEnd, gapSupportEnd]
  ring

theorem gapEnergy_continuousOn : ContinuousOn gapEnergy (Icc 0 gapParamEnd) := by
  apply (continuousOn_id.pow 3).div (continuousOn_const.sub (continuousOn_id.pow 2))
  intro t ht
  have ht2 : t ^ 2 ≤ gapParamEnd ^ 2 := pow_le_pow_left₀ ht.1 ht.2 2
  rw [gapParamEnd_facts.2.1] at ht2
  change 1 - t ^ 2 ≠ 0
  linarith

theorem gapEnergy_strictMonoOn : StrictMonoOn gapEnergy (Icc 0 gapParamEnd) := by
  intro a ha b hb hab
  have ha2 : a ^ 2 ≤ 3 / 4 := by
    have := pow_le_pow_left₀ ha.1 ha.2 2
    simpa only [gapParamEnd_facts.2.1] using this
  have hb2 : b ^ 2 ≤ 3 / 4 := by
    have := pow_le_pow_left₀ hb.1 hb.2 2
    simpa only [gapParamEnd_facts.2.1] using this
  unfold gapEnergy
  calc a ^ 3 / (1 - a ^ 2) ≤ a ^ 3 / (1 - b ^ 2) :=
      div_le_div_of_nonneg_left (pow_nonneg ha.1 _) (by linarith)
        (by nlinarith [pow_le_pow_left₀ ha.1 hab.le 2])
    _ < b ^ 3 / (1 - b ^ 2) :=
      div_lt_div_of_pos_right (pow_lt_pow_left₀ hab ha.1 (by norm_num)) (by linarith)

/-- Every energy strictly between zero and `gapSupportEnd` has a positive parameter
strictly below `gapParamEnd`. -/
theorem gapEnergy_surj {E : ℝ} (hE : 0 < E) (hEa : E < gapSupportEnd) :
    ∃ t : ℝ, 0 < t ∧ t < gapParamEnd ∧ gapEnergy t = E := by
  have hz0 : gapEnergy 0 = 0 := by simp [gapEnergy]
  have hrange : E ∈ Icc (gapEnergy 0) (gapEnergy gapParamEnd) := by
    rw [hz0, gapEnergy_end]
    exact ⟨hE.le, hEa.le⟩
  obtain ⟨t, ht, hEt⟩ := intermediate_value_Icc gapParamEnd_facts.1.le
    gapEnergy_continuousOn hrange
  refine ⟨t, lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_, hEt⟩
  · intro he
    subst t
    simp [gapEnergy] at hEt
    linarith
  · intro he
    subst t
    rw [gapEnergy_end] at hEt
    linarith

end AnisotropicLocalLaws
