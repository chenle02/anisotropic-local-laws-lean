import AnisotropicLocalLaws.Edge.InternalCubic
import AnisotropicLocalLaws.Edge.SignedModel

/-! # Boundary values for the signed diagonal model

`signed_boundary_of_root` identifies boundary values from an upper half-plane root.
`signed_boundary` evaluates them at the explicit cubic root for positive interior parameters.
-/

open MeasureTheory Filter Set
open scoped Matrix Matrix.Norms.L2Operator Topology

namespace AnisotropicLocalLaws

private theorem cubicMap_deriv {h : ℂ} (hh : h ^ 2 - 1 ≠ 0) :
    HasDerivAt gapCubicMap (h ^ 2 * (h ^ 2 - 3) / (h ^ 2 - 1) ^ 2) h := by
  have hd := ((hasDerivAt_id h).pow 3).div (((hasDerivAt_id h).pow 2).sub_const 1) hh
  refine hd.congr_deriv ?_
  norm_num only [Pi.pow_apply, id_eq, Nat.reduceSub, Nat.cast_ofNat, mul_one]
  field_simp
  ring

private theorem signed_reparam (k : ℕ) (hk : 1 ≤ k) {h : ℂ} (hh : 0 < h.im) :
    h + phi (signedA k) (-h⁻¹) = gapCubicMap h := by
  have h0 : h ≠ 0 := by intro hc; rw [hc, Complex.zero_im] at hh; linarith
  have hs : 0 < (-h⁻¹).im := by
    rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_pos hh (Complex.normSq_pos.mpr h0)
  have hp : 1 + -h⁻¹ ≠ 0 := by simpa using one_add_real_mul_ne hs (1 : ℝ)
  have hm : 1 - -h⁻¹ ≠ 0 := by simpa using one_add_real_mul_ne hs (-1 : ℝ)
  have h1 : -1 + h ≠ 0 := by
    intro hc
    have hi := congrArg Complex.im hc
    simp only [Complex.add_im, Complex.neg_im, Complex.one_im, Complex.zero_im,
      neg_zero, zero_add] at hi
    exact hh.ne' hi
  have h2 : 1 + h ≠ 0 := by
    intro hc
    have hi := congrArg Complex.im hc
    simp only [Complex.add_im, Complex.one_im, Complex.zero_im, zero_add] at hi
    exact hh.ne' hi
  have hq : -1 + h ^ 2 ≠ 0 := by
    have he : -1 + h ^ 2 = (-1 + h) * (1 + h) := by ring
    rw [he]
    exact mul_ne_zero h1 h2
  have hq' : h ^ 2 - 1 ≠ 0 := by simpa only [sub_eq_add_neg, add_comm] using hq
  have hpcalc : (1 + -h⁻¹)⁻¹ = h / (-1 + h) := by
    have he : 1 + -h⁻¹ = (-1 + h) / h := by field_simp; ring
    rw [he, inv_div]
  have hmcalc : (1 - -h⁻¹)⁻¹ = h / (1 + h) := by
    have he : 1 - -h⁻¹ = (1 + h) / h := by field_simp; ring
    rw [he, inv_div]
  rw [signed_phi k hk hp hm]
  rw [hpcalc, hmcalc]
  unfold gapCubicMap
  field_simp
  ring

/-- An upper half-plane root of the cubic map with nonzero real part gives the boundary
parameter and the negative reciprocal Stieltjes boundary value. -/
theorem signed_boundary_of_root (k : ℕ) (hk : 1 ≤ k) {E : ℝ} {h : ℂ}
    (hre : h.re ≠ 0) (him : 0 < h.im) (hval : gapCubicMap h = (E : ℂ)) :
    hBdry (0 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ) (signedA k) E = h ∧
      mBdry (0 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ) (signedA k) E = -h⁻¹ := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have h0 : h ≠ 0 := by intro hc; rw [hc, Complex.zero_im] at him; linarith
  have hsq (a : ℝ) : h ^ 2 - (a : ℂ) ≠ 0 := by
    intro hc
    have hi := congrArg Complex.im hc
    simp only [pow_two, Complex.sub_im, Complex.mul_im, Complex.ofReal_im,
      Complex.zero_im, sub_zero] at hi
    exact (mul_ne_zero hre him.ne') (by linarith [hi])
  have hf : AnalyticAt ℂ gapCubicMap (h) :=
    (analyticAt_id.pow 3).div ((analyticAt_id.pow 2).sub analyticAt_const) (hsq 1)
  have hf' : deriv gapCubicMap (h) ≠ 0 := by
    rw [(cubicMap_deriv (hsq 1)).deriv]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 h0) (hsq 3)) (pow_ne_zero 2 (hsq 1))
  obtain ⟨g, hg, hgr, hgc⟩ : ∃ g : ℂ → ℂ, AnalyticAt ℂ g (E : ℂ) ∧
      (∀ᶠ z in 𝓝 (E : ℂ), gapCubicMap (g z) = z) ∧
      g (E : ℂ) = h := by
    refine ⟨hf.hasStrictDerivAt.localInverse _ _ _ hf', ?_, ?_, ?_⟩
    · simpa only [hval] using hf.analyticAt_localInverse hf'
    · simpa only [hval] using hf.hasStrictDerivAt.eventually_right_inverse hf'
    · have h := (hf.hasStrictDerivAt.eventually_left_inverse hf').self_of_nhds
      simpa only [hval] using h
  have hgi : ∀ᶠ z in 𝓝 (E : ℂ), 0 < (g z).im := by
    have hlim := (Complex.continuous_im.tendsto _).comp hg.continuousAt.tendsto
    exact hlim.eventually_const_lt (by rwa [hgc])
  have heq : ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] (E : ℂ),
      hdet (0 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ) (signedA k) z = g z := by
    filter_upwards [hgr.filter_mono nhdsWithin_le_nhds,
      hgi.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hi hzi
    have hg0 : g z ≠ 0 := by intro hc; rw [hc, Complex.zero_im] at hi; linarith
    have hs : 0 < (-(g z)⁻¹).im := by
      rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
      exact div_pos hi (Complex.normSq_pos.mpr hg0)
    have hp : phi (signedA k) (-(g z)⁻¹) = z - g z := by
      have h := signed_reparam k hk hi
      rw [hz] at h
      linear_combination h
    have hsol : SolvesDyson (0 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ)
        (signedA k) z (-(g z)⁻¹) := by
      refine ⟨hs, ?_⟩
      rw [signed_trace k hk, hp, sub_sub_cancel_left, inv_neg]
    have hm := (existsUnique_solvesDyson
      (B := (0 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ))
      Matrix.transpose_zero (signedA_symm k) hzi).unique
      (mdet_spec Matrix.transpose_zero (signedA_symm k) hzi) hsol
    rw [hdet, hm, hp, sub_sub_cancel]
  have hh : Tendsto
      (hdet (0 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ) (signedA k))
      (𝓝[{z : ℂ | 0 < z.im}] (E : ℂ)) (𝓝 (h)) := by
    have hl : Tendsto g (𝓝[{z : ℂ | 0 < z.im}] (E : ℂ))
        (𝓝 (g (E : ℂ))) :=
      hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [hgc] at hl
    exact hl.congr' (heq.mono fun z hz => hz.symm)
  have hhv := hh.comp (tendsto_vertical (E))
  have hm : Tendsto (fun η : ℝ => mdet
      (0 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ) (signedA k)
        ((E : ℂ) + (η : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 (-(h)⁻¹)) := by
    refine (hhv.inv₀ h0).neg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η hη
    exact (signed_mdet k hk (by simpa using hη)).symm
  exact ⟨hhv.limUnder_eq, hm.limUnder_eq⟩

/-- For positive interior parameters, the boundary values are `gapRoot t` and its
negative reciprocal. -/
theorem signed_boundary (k : ℕ) (hk : 1 ≤ k) {t : ℝ}
    (ht : 0 < t) (ht2 : t ^ 2 < 3 / 4) :
    hBdry (0 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ) (signedA k) (gapEnergy t) =
        gapRoot t ∧
      mBdry (0 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ) (signedA k) (gapEnergy t) =
        -(gapRoot t)⁻¹ := by
  obtain ⟨hre, him, -, hval⟩ := gapRoot_facts ht ht2
  exact signed_boundary_of_root k hk hre.ne' him hval

end AnisotropicLocalLaws
