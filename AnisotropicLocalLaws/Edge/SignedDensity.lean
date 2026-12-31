import AnisotropicLocalLaws.Edge.SignedSupport

/-! # Density behavior in the signed diagonal model

`small_imh_large_density` gives support near zero and unbounded density with small parameter.
`signed_trim_density` bounds the density below on trimmed intervals away from zero,
uniformly in the number of signed diagonal copies.
-/

open MeasureTheory Filter Set
open scoped Matrix Matrix.Norms.L2Operator Topology

namespace AnisotropicLocalLaws

/-- The signed model has support containing `[-1, 1]` and points near zero with arbitrarily
large density and arbitrarily small boundary parameter of positive imaginary part. -/
theorem small_imh_large_density (k : ℕ) (hk : 1 ≤ k) :
    Icc (-1) 1 ⊆ (detLaw (0 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ)
      (signedA k)).support ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ E : ℝ, 0 < |E| ∧ |E| ≤ ε ∧
      E ∉ excSet (0 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ) (signedA k) ∧
      ε⁻¹ ≤ rhoDet (0 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ) (signedA k) E ∧
      0 < (hBdry (0 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ) (signedA k) E).im ∧
      (hBdry (0 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ) (signedA k) E).im ≤ ε ∧
      ‖hBdry (0 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ) (signedA k) E‖ ≤ ε :=
  ⟨signed_support_inner k hk, fun _ hε hε1 => signed_pointwise k hk hε hε1⟩

/-- On a trimmed support interval away from zero, the density has a positive lower bound
uniformly in the number of positive and negative diagonal copies. -/
theorem signed_trim_density {τ' : ℝ} (htau : 0 < τ') (htau1 : τ' < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (k : ℕ), 1 ≤ k → ∀ E : ℝ, E ≠ 0 →
      E ∈ Icc (-gapSupportEnd + τ') (gapSupportEnd - τ') →
        c ≤ rhoDet (0 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ) (signedA k) E := by
  obtain ⟨t₀, ht₀, ht₀b, hT⟩ := gapEnergy_surj
    (E := gapSupportEnd - τ' / 2) (by linarith [gapSupportEnd_gt_one]) (by linarith)
  have ht₀2 : t₀ ^ 2 < 3 / 4 := by
    have := pow_lt_pow_left₀ ht₀b ht₀.le (by norm_num : (2 : ℕ) ≠ 0)
    rwa [gapParamEnd_facts.2.1] at this
  have hrad : 0 < 3 - 4 * t₀ ^ 2 := by linarith
  refine ⟨√(3 - 4 * t₀ ^ 2) / (2 * Real.pi), by positivity, ?_⟩
  intro k hk E hE0 hE
  have ha : |E| ≤ gapSupportEnd - τ' := abs_le.mpr ⟨by linarith [hE.1], hE.2⟩
  obtain ⟨t, ht, htb, hEt⟩ := gapEnergy_surj (abs_pos.mpr hE0) (by linarith)
  have ht2 : t ^ 2 < 3 / 4 := by
    have := pow_lt_pow_left₀ htb ht.le (by norm_num : (2 : ℕ) ≠ 0)
    rwa [gapParamEnd_facts.2.1] at this
  have htt₀ : t ≤ t₀ := by
    by_contra hc
    have hlt := gapEnergy_strictMonoOn ⟨ht₀.le, ht₀b.le⟩ ⟨ht.le, htb.le⟩ (lt_of_not_ge hc)
    rw [hT, hEt] at hlt
    linarith
  have hρ : rhoDet (0 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ) (signedA k) E =
      √(3 - 4 * t ^ 2) / (2 * Real.pi * t) := by
    rcases lt_or_gt_of_ne hE0 with he | he
    · have heq : E = -gapEnergy t := by rw [hEt, abs_of_neg he]; ring
      rw [heq, signed_density_neg k hk ht ht2]
    · have heq : E = gapEnergy t := by rw [hEt, abs_of_pos he]
      rw [heq, signed_density k hk ht ht2]
  rw [hρ]
  calc √(3 - 4 * t₀ ^ 2) / (2 * Real.pi)
      ≤ √(3 - 4 * t₀ ^ 2) / (2 * Real.pi * t) :=
        div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity)
          (by nlinarith [htb.trans gapParamEnd_facts.2.2, Real.pi_pos])
    _ ≤ _ := div_le_div_of_nonneg_right
      (Real.sqrt_le_sqrt (by nlinarith [pow_le_pow_left₀ ht.le htt₀ 2])) (by positivity)

end AnisotropicLocalLaws
