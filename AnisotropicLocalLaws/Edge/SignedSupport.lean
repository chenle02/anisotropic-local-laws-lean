import AnisotropicLocalLaws.Edge.SignedParameter
import AnisotropicLocalLaws.Edge.SignedValues

/-! # Interior support and negative boundary values of the signed model

`signed_root_mem_support` places energies with an upper half-plane root in the support.
`signed_negative_boundary` and `signed_density_neg` compute the negative-energy values.
`signed_support_inner` places [-1, 1] in the support for every positive number of copies.
-/

open MeasureTheory Filter Set
open scoped Matrix Matrix.Norms.L2Operator Topology

namespace AnisotropicLocalLaws

theorem signed_root_mem_support (k : ℕ) (hk : 1 ≤ k) {E : ℝ} {h : ℂ}
    (hre : h.re ≠ 0) (him : 0 < h.im) (hval : gapCubicMap h = (E : ℂ)) :
    E ∈ (detLaw (0 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ) (signedA k)).support := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hb := (signed_boundary_of_root k hk hre him hval).2
  have h0 : h ≠ 0 := by intro hc; rw [hc, Complex.zero_im] at him; linarith
  have hs : 0 < (-h⁻¹).im := by
    rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_pos him (Complex.normSq_pos.mpr h0)
  by_contra hoff
  have hv : Tendsto (fun η : ℝ => mdet
      (0 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ) (signedA k)
        ((E : ℂ) + (η : ℂ) * Complex.I)) (𝓝[>] 0)
      (𝓝 (mReal (Fin k ⊕ Fin k) (Fin k ⊕ Fin k)
        (detLaw (0 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ) (signedA k)) E : ℂ)) := by
    apply tendsto_mdet_of_tendsto Matrix.transpose_zero (signedA_symm k) hoff
      ((tendsto_vertical E).mono_right nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with η hη
    simpa using hη
  have heq : mBdry (0 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ) (signedA k) E =
      (mReal (Fin k ⊕ Fin k) (Fin k ⊕ Fin k)
        (detLaw (0 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ) (signedA k)) E : ℂ) := hv.limUnder_eq
  rw [hb] at heq
  have hi := congrArg Complex.im heq
  rw [Complex.ofReal_im] at hi
  exact hs.ne' hi

theorem signed_negative_boundary (k : ℕ) (hk : 1 ≤ k) {t : ℝ}
    (ht : 0 < t) (ht2 : t ^ 2 < 3 / 4) :
    hBdry (0 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ) (signedA k) (-gapEnergy t) =
        -star (gapRoot t) ∧
      mBdry (0 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ) (signedA k) (-gapEnergy t) =
        -(-star (gapRoot t))⁻¹ := by
  obtain ⟨hre, him, -, hval⟩ := gapRoot_facts ht ht2
  apply signed_boundary_of_root k hk
  · simpa using hre.ne'
  · simpa using him
  · have hid : gapCubicMap (-star (gapRoot t)) = -star (gapCubicMap (gapRoot t)) := by
      simp [gapCubicMap]; ring
    rw [hid, hval]
    simp

theorem signed_density_neg (k : ℕ) (hk : 1 ≤ k) {t : ℝ}
    (ht : 0 < t) (ht2 : t ^ 2 < 3 / 4) :
    rhoDet (0 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ) (signedA k) (-gapEnergy t) =
      √(3 - 4 * t ^ 2) / (2 * Real.pi * t) := by
  have hb := (signed_negative_boundary k hk ht ht2).2
  have hn := (gapRoot_facts ht ht2).2.2.1
  have hd : 0 < 1 - t ^ 2 := by linarith
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  rw [rhoDet, hb, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  simp only [Complex.star_def, Complex.normSq_neg, Complex.normSq_conj, Complex.neg_im,
    Complex.conj_im, neg_neg]
  rw [hn]
  simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add, gapRoot]
  field_simp

/-- For every positive number of signed diagonal copies, the deterministic support
contains the interval `[-1, 1]`. -/
theorem signed_support_inner (k : ℕ) (hk : 1 ≤ k) :
    Icc (-1) 1 ⊆ (detLaw (0 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ)
      (signedA k)).support := by
  have hpos : Ioo 0 gapSupportEnd ⊆
      (detLaw (0 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ) (signedA k)).support := by
    intro E hE
    obtain ⟨t, ht, htb, rfl⟩ := gapEnergy_surj hE.1 hE.2
    have ht2 : t ^ 2 < 3 / 4 := by
      have := pow_lt_pow_left₀ htb ht.le (by norm_num : (2 : ℕ) ≠ 0)
      rwa [gapParamEnd_facts.2.1] at this
    obtain ⟨hre, him, -, hval⟩ := gapRoot_facts ht ht2
    exact signed_root_mem_support k hk hre.ne' him hval
  have hzero : (0 : ℝ) ∈
      (detLaw (0 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ) (signedA k)).support := by
    have hc := closure_minimal hpos Measure.isClosed_support
    rw [closure_Ioo (by linarith [gapSupportEnd_gt_one] : (0 : ℝ) ≠ gapSupportEnd)] at hc
    exact hc ⟨le_rfl, by linarith [gapSupportEnd_gt_one]⟩
  intro E hE
  rcases lt_trichotomy E 0 with he | rfl | he
  · obtain ⟨t, ht, htb, hval⟩ := gapEnergy_surj (E := -E) (by linarith)
      (by linarith [hE.1, gapSupportEnd_gt_one])
    have ht2 : t ^ 2 < 3 / 4 := by
      have := pow_lt_pow_left₀ htb ht.le (by norm_num : (2 : ℕ) ≠ 0)
      rwa [gapParamEnd_facts.2.1] at this
    obtain ⟨hre, him, -, hroot⟩ := gapRoot_facts ht ht2
    apply signed_root_mem_support k hk (h := -star (gapRoot t))
    · simpa using hre.ne'
    · simpa using him
    · have hid : gapCubicMap (-star (gapRoot t)) = -star (gapCubicMap (gapRoot t)) := by
        simp [gapCubicMap]; ring
      rw [hid, hroot, hval]
      simp
  · exact hzero
  · exact hpos ⟨he, by linarith [hE.2, gapSupportEnd_gt_one]⟩

end AnisotropicLocalLaws
