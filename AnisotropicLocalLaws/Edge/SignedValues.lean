import AnisotropicLocalLaws.Edge.SignedBranch

/-! # Explicit density values and small boundary parameters

`signed_density` computes the density at parametrized positive energies.
`signed_pointwise` finds points near zero with large density and a small boundary parameter.
These formulas hold for every positive number of signed diagonal copies.
-/

open MeasureTheory Filter Set
open scoped Matrix Matrix.Norms.L2Operator Topology

namespace AnisotropicLocalLaws

/-- At energy `gapEnergy t`, the signed model density is `√(3 - 4*t^2)/(2*π*t)`,
independently of the number of copies. -/
theorem signed_density (k : ℕ) (hk : 1 ≤ k) {t : ℝ}
    (ht : 0 < t) (ht2 : t ^ 2 < 3 / 4) :
    rhoDet (0 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ) (signedA k) (gapEnergy t) =
      √(3 - 4 * t ^ 2) / (2 * Real.pi * t) := by
  have hb := (signed_boundary k hk ht ht2).2
  have hn := (gapRoot_facts ht ht2).2.2.1
  have hd : 0 < 1 - t ^ 2 := by linarith
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  rw [rhoDet, hb, Complex.neg_im, Complex.inv_im, neg_div, neg_neg, hn]
  simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add, gapRoot]
  field_simp

private theorem root_norm_small {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1 / 4) :
    ‖gapRoot t‖ ≤ 2 * t := by
  have ht2 : t ^ 2 < 3 / 4 := by nlinarith
  have hd : 0 < 1 - t ^ 2 := by linarith
  have hn := (gapRoot_facts ht ht2).2.2.1
  have hs : ‖gapRoot t‖ ^ 2 ≤ (2 * t) ^ 2 := by
    rw [Complex.sq_norm, hn, div_le_iff₀ hd]
    have hc : t ^ 2 ≤ 1 / 16 := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 3 - 4 * t ^ 2 by linarith)]
  nlinarith [norm_nonneg (gapRoot t)]

/-- Arbitrarily close to zero outside the exceptional set, the signed model density
is large while the boundary parameter has small norm and positive small imaginary part. -/
theorem signed_pointwise (k : ℕ) (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ E : ℝ, 0 < |E| ∧ |E| ≤ ε ∧
      E ∉ excSet (0 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ) (signedA k) ∧
      ε⁻¹ ≤ rhoDet (0 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ) (signedA k) E ∧
      0 < (hBdry (0 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ) (signedA k) E).im ∧
      (hBdry (0 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ) (signedA k) E).im ≤ ε ∧
      ‖hBdry (0 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ) (signedA k) E‖ ≤ ε := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let t := ε / (4 * Real.pi)
  have ht : 0 < t := div_pos hε (by positivity)
  have hte : 4 * Real.pi * t = ε := by dsimp [t]; field_simp
  have ht1 : t ≤ 1 / 4 := by
    dsimp [t]
    rw [div_le_iff₀ (by positivity)]
    linarith [Real.pi_gt_three]
  have ht2 : t ^ 2 < 3 / 4 := by nlinarith
  have hd : 0 < 1 - t ^ 2 := by linarith
  have hE : 0 < gapEnergy t := div_pos (pow_pos ht _) hd
  have hn : ‖gapRoot t‖ ≤ ε := by
    refine (root_norm_small ht ht1).trans ?_
    nlinarith [Real.pi_gt_three]
  have hEt : gapEnergy t ≤ 2 * t := by
    unfold gapEnergy
    rw [div_le_iff₀ hd]
    have hc := mul_le_mul_of_nonneg_left (show t ^ 2 ≤ 1 / 16 by nlinarith) ht.le
    nlinarith
  have hEε : |gapEnergy t| ≤ ε := by
    rw [abs_of_pos hE]
    exact hEt.trans ((le_trans (by nlinarith [Real.pi_gt_three] : 2 * t ≤ ε) le_rfl))
  have hr1 : 1 ≤ √(3 - 4 * t ^ 2) := by
    have hs := Real.sq_sqrt (show 0 ≤ 3 - 4 * t ^ 2 by nlinarith)
    nlinarith [Real.sqrt_nonneg (3 - 4 * t ^ 2)]
  have hρ : ε⁻¹ ≤ √(3 - 4 * t ^ 2) / (2 * Real.pi * t) := by
    calc ε⁻¹ ≤ 2 / ε := by rw [div_eq_mul_inv]; nlinarith [inv_pos.mpr hε]
      _ = 1 / (2 * Real.pi * t) := by dsimp [t]; field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_right hr1 (by positivity)
  have hb := (signed_boundary k hk ht ht2).1
  have hi := (gapRoot_facts ht ht2).2.1
  refine ⟨gapEnergy t, by simpa only [abs_of_pos hE] using hE, hEε, ?_, ?_, ?_, ?_, ?_⟩
  · intro hc
    have hs := hc.1
    rw [spectrum.zero_eq, mem_singleton_iff] at hs
    exact hE.ne' hs
  · rw [signed_density k hk ht ht2]
    exact hρ
  · rw [hb]
    exact hi
  · rw [hb]
    exact (Complex.im_le_norm _).trans hn
  · rw [hb]
    exact hn

end AnisotropicLocalLaws
