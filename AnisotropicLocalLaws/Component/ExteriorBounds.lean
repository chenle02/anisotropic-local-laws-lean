import AnisotropicLocalLaws.Component.ExteriorPoint

/-! # Deterministic bounds away from the support

`ThetaOut` restricts the real part to a bounded region separated from the limiting support.
`ext_im_bounds` compares Im m and Im h with Im z on this domain.
`ext_norm_bounds` bounds M and R, and `bulk_ext_bounds_ii` combines these estimates.
-/

open MeasureTheory Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

/-- `Θ̃^out(τ, τ')`: `|E| ≤ τ⁻¹`, `dist(E, supp F) ≥ τ'`, `0 < η ≤ τ⁻¹`. -/
def ThetaOut (F : Measure ℝ) (τ τ' : ℝ) : Set ℂ :=
  {z | |z.re| ≤ τ⁻¹ ∧ τ' ≤ Metric.infDist z.re F.support ∧ 0 < z.im ∧ z.im ≤ τ⁻¹}

/-- `L' = 2(τ₀⁻¹ + C₁ + 1)²/τ'²`, with `C₁ = imhH τ τ₀ = 8τ₀⁻²(1 + 2τ⁻¹)`, the bound of `|h|` on
`|z| ≤ 2τ⁻¹`. -/
noncomputable def Lext (τ τ₀ τ' : ℝ) : ℝ := 2 * (τ₀⁻¹ + imhH τ τ₀ + 1) ^ 2 / τ' ^ 2

/-- The exterior scale `min{τ₀²τ'²/(2L'), τ'/(2 + 4τ₀⁻³L'²τ'⁻²)}`, where `L' = Lext τ τ₀ τ'`. -/
noncomputable def nuExt (τ τ₀ τ' : ℝ) : ℝ :=
  min (τ₀ ^ 2 * τ' ^ 2 / (2 * Lext τ τ₀ τ'))
    (τ' / (2 + 4 * (τ₀ ^ 3)⁻¹ * Lext τ τ₀ τ' ^ 2 * (τ' ^ 2)⁻¹))

/-- The norm bound `imhUp (nuExt τ τ₀ τ') τ τ₀` for M and R on the exterior domain. -/
noncomputable def Kext (τ τ₀ τ' : ℝ) : ℝ := imhUp (nuExt τ τ₀ τ') τ τ₀

section Const
variable {τ τ₀ τ' : ℝ}

theorem Lext_pos (hτ : 0 < τ) (h0 : 0 < τ₀) (h' : 0 < τ') : 0 < Lext τ τ₀ τ' := by
  have := imhH_pos hτ h0
  unfold Lext; positivity

theorem nuExt_pos (hτ : 0 < τ) (h0 : 0 < τ₀) (h' : 0 < τ') : 0 < nuExt τ τ₀ τ' := by
  have := Lext_pos hτ h0 h'
  unfold nuExt; exact lt_min (by positivity) (by positivity)

theorem two_le_inv_nuExt (hτ : 0 < τ) (h0 : 0 < τ₀) (h' : 0 < τ') :
    2 / τ' ≤ (nuExt τ τ₀ τ')⁻¹ := by
  have hL := Lext_pos hτ h0 h'
  have h1 : nuExt τ τ₀ τ' ≤ τ' / 2 := by
    refine (min_le_right _ _).trans ?_
    have : 0 ≤ 4 * (τ₀ ^ 3)⁻¹ * Lext τ τ₀ τ' ^ 2 * (τ' ^ 2)⁻¹ := by positivity
    gcongr; linarith
  calc 2 / τ' = (τ' / 2)⁻¹ := by rw [inv_div]
    _ ≤ _ := inv_anti₀ (nuExt_pos hτ h0 h') h1

theorem two_Lext_le_inv_nuExt (hτ : 0 < τ) (h0 : 0 < τ₀) (h01 : τ₀ ≤ 1) (h' : 0 < τ')
    (h1' : τ' ≤ 1) : 2 * Lext τ τ₀ τ' ≤ (nuExt τ τ₀ τ')⁻¹ := by
  have hL := Lext_pos hτ h0 h'
  have h1 : nuExt τ τ₀ τ' ≤ (2 * Lext τ τ₀ τ')⁻¹ := by
    refine (min_le_left _ _).trans ?_
    rw [← one_div]
    have : τ₀ ^ 2 * τ' ^ 2 ≤ 1 :=
      (mul_le_of_le_one_right (by positivity) (pow_le_one₀ h'.le h1')).trans
        (pow_le_one₀ h0.le h01)
    gcongr
  calc 2 * Lext τ τ₀ τ' = ((2 * Lext τ τ₀ τ')⁻¹)⁻¹ := by rw [inv_inv]
    _ ≤ _ := inv_anti₀ (nuExt_pos hτ h0 h') h1

theorem nuExt_le_half (hτ : 0 < τ) (h0 : 0 < τ₀) (h' : 0 < τ') (h1' : τ' ≤ 1) :
    nuExt τ τ₀ τ' ≤ 1 / 2 := by
  have h := two_le_inv_nuExt hτ h0 h'
  have h2 : 2 ≤ 2 / τ' := by rw [le_div_iff₀ h']; linarith
  have := inv_anti₀ two_pos (h2.trans h)
  rwa [inv_inv, ← one_div] at this

/-- `ν⁻¹ + 2ν⁻¹τ₀⁻¹ ≤ Kext`. -/
theorem le_Kext (hτ : 0 < τ) (h0 : 0 < τ₀) (h01 : τ₀ ≤ 1) (h' : 0 < τ') (h1' : τ' ≤ 1) :
    (nuExt τ τ₀ τ')⁻¹ + 2 * (nuExt τ τ₀ τ')⁻¹ * τ₀⁻¹ ≤ Kext τ τ₀ τ' := by
  have hν := nuExt_pos hτ h0 h'
  have hν1 : nuExt τ τ₀ τ' ≤ 1 := (nuExt_le_half hτ h0 h' h1').trans (by norm_num)
  have hc := imhLow_pos hν hτ h0
  have hc1 := imhLow_le_one hν hν1 hτ h0 h01
  rw [Kext, imhUp]
  have e : 2 * (nuExt τ τ₀ τ')⁻¹ * τ₀⁻¹ = 2 / (nuExt τ τ₀ τ' * τ₀) := by field_simp
  rw [e]
  have h1 : nuExt τ τ₀ τ' * τ₀ * imhLow (nuExt τ τ₀ τ') τ τ₀ ≤ nuExt τ τ₀ τ' * τ₀ :=
    mul_le_of_le_one_right (by positivity) hc1
  have h2 : 2 / (nuExt τ τ₀ τ' * τ₀) ≤
      2 / (nuExt τ τ₀ τ' * τ₀ * imhLow (nuExt τ τ₀ τ') τ τ₀) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) h1
  linarith

end Const

section Bounds
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  [Nonempty p] [Nonempty n] {B : Matrix p p ℝ} {A : Matrix n n ℝ} {F : Measure ℝ}

theorem zpt_re_im (z : ℂ) : zpt z.re z.im = z := Complex.re_add_im z

/-- `F` is carried at distance `dist(E, supp F)` from `E`. -/
theorem ae_dist_of_infDist {E d : ℝ} (hE : d ≤ Metric.infDist E F.support) :
    ∀ᵐ t ∂F, d ≤ |t - E| := by
  filter_upwards [Measure.support_mem_ae (μ := F)] with t ht
  have := Metric.infDist_le_dist_of_mem (x := E) ht
  rw [Real.dist_eq, abs_sub_comm] at this
  exact hE.trans this

theorem norm_le_of_mem_ThetaOut {τ τ' : ℝ} {z : ℂ} (hz : z ∈ ThetaOut F τ τ') :
    ‖z‖ ≤ 2 * τ⁻¹ := by
  have := norm_zpt_le z.re z.im
  rw [zpt_re_im, abs_of_pos hz.2.2.1] at this
  linarith [hz.1, hz.2.2.2]

/-- Away from the support, Im m and Im h are bounded above and below by explicit positive
multiples of Im z, under the matrix norm and aspect ratio bounds. -/
theorem ext_im_bounds (hB : Bᵀ = B) (hA : Aᵀ = A) (hF : IsLimitLaw B A F) {τ τ₀ τ' : ℝ}
    (hτ : 0 < τ) (h0 : 0 < τ₀) (h01 : τ₀ ≤ 1) (h' : 0 < τ') (hnA : ‖cx A‖ ≤ τ₀⁻¹)
    (hnB : ‖cx B‖ ≤ τ₀⁻¹)
    (hy1 : τ₀ ≤ (Fintype.card p : ℝ) / Fintype.card n)
    (hy2 : (Fintype.card p : ℝ) / Fintype.card n ≤ τ₀⁻¹) {z : ℂ} (hz : z ∈ ThetaOut F τ τ') :
    (z.im ≤ (z - phi A (mdet B A z)).im ∧
      (z - phi A (mdet B A z)).im ≤ (τ₀⁻¹ + imhH τ τ₀) ^ 2 / τ' ^ 2 * z.im) ∧
    (τ₀ / (τ₀⁻¹ + imhH τ τ₀) ^ 2 * z.im ≤ (mdet B A z).im ∧
      (mdet B A z).im ≤ τ₀⁻¹ / τ' ^ 2 * z.im) := by
  have hC1 := imhH_pos hτ h0
  have hη := hz.2.2.1
  have hy : 0 < yr p n := yr_pos
  have hbc : 0 < τ₀⁻¹ + imhH τ τ₀ := by positivity
  have hc : ‖hdet B A z‖ ≤ imhH τ τ₀ := by
    refine (norm_h_le hB hA hη h0 h01 hnA hnB hy2).trans ?_
    have := norm_le_of_mem_ThetaOut hz
    unfold imhH; gcongr
  have h1 := im_le_im_hdet hB hA hη
  have h2 := im_hdet_le hB hA hη hnB hc
  have h3 := im_mdet_le hF h' (ae_dist_of_infDist hz.2.1) hη
  rw [zpt_re_im] at h3
  refine ⟨⟨h1, ?_⟩, ?_, ?_⟩
  · have h4 := h2.trans h3
    have h5 : yr p n * ((hdet B A z).im / (τ₀⁻¹ + imhH τ τ₀) ^ 2) ≤ yr p n * (z.im / τ' ^ 2) := by
      calc _ = yr p n / (τ₀⁻¹ + imhH τ τ₀) ^ 2 * (hdet B A z).im := by ring
        _ ≤ _ := h4
        _ = _ := by ring
    have h6 := le_of_mul_le_mul_left h5 hy
    rw [div_le_iff₀ (by positivity)] at h6
    refine h6.trans (le_of_eq ?_)
    ring
  · refine le_trans ?_ h2
    refine mul_le_mul ?_ h1 hη.le (by positivity)
    gcongr; exact hy1
  · refine h3.trans ?_
    calc yr p n * z.im / τ' ^ 2 = yr p n / τ' ^ 2 * z.im := by ring
      _ ≤ _ := by gcongr; exact hy2

/-- Small perturbation of an inverse: if `X = X₀ + c X W` with `‖W‖ ≤ w`, `|c| w ≤ 1/2`, then
`‖X‖ ≤ 2‖X₀‖`. -/
theorem norm_le_two_mul_of_resolvent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X X₀ W : Matrix ι ι ℂ} {c : ℂ} {w : ℝ} (h : X - X₀ = c • (X * W)) (hW : ‖W‖ ≤ w)
    (hc : ‖c‖ * w ≤ 1 / 2) : ‖X‖ ≤ 2 * ‖X₀‖ := by
  have h1 : ‖X - X₀‖ ≤ ‖X‖ / 2 := by
    rw [h, norm_smul]
    calc ‖c‖ * ‖X * W‖ ≤ ‖c‖ * (‖X‖ * w) := by
          gcongr; exact (norm_mul_le _ _).trans (by gcongr)
      _ = ‖X‖ * (‖c‖ * w) := by ring
      _ ≤ ‖X‖ * (1 / 2) := by gcongr
      _ = _ := by ring
  have h2 := norm_add_le (X - X₀) X₀
  rw [sub_add_cancel] at h2
  linarith

/-- On the exterior domain, `‖M‖ + ‖R‖ ≤ Kext τ τ₀ τ'` under the matrix norm and
aspect ratio bounds. -/
theorem ext_norm_bounds (hB : Bᵀ = B) (hA : Aᵀ = A) (hF : IsLimitLaw B A F) {τ τ₀ τ' : ℝ}
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (h0 : 0 < τ₀) (h01 : τ₀ ≤ 1) (h' : 0 < τ') (h1' : τ' ≤ 1)
    (hnA : ‖cx A‖ ≤ τ₀⁻¹) (hnB : ‖cx B‖ ≤ τ₀⁻¹)
    (hy1 : τ₀ ≤ (Fintype.card p : ℝ) / Fintype.card n)
    (hy2 : (Fintype.card p : ℝ) / Fintype.card n ≤ τ₀⁻¹)
    {z : ℂ} (hz : z ∈ ThetaOut F τ τ') :
    ‖Mof B z (phi A (mdet B A z))‖ + ‖Rof A (mdet B A z)‖ ≤ Kext τ τ₀ τ' := by
  have hη := hz.2.2.1
  rcases le_total (nuExt τ τ₀ τ') z.im with hν | hν
  · exact (Imh_criterion hB hA h0 h01 hnA hnB hy1 hy2 (nuExt_pos hτ h0 h')
      ((nuExt_le_half hτ h0 h' h1').trans (by norm_num)) hτ hη (norm_le_of_mem_ThetaOut hz)
      (hν.trans (im_le_im_hdet hB hA hη))).1
  have hglob : ∀ z : ℂ, 0 < z.im → ‖hdet B A z‖ ≤ 8 * τ₀⁻¹ ^ 2 * (1 + ‖z‖) := fun z hz =>
    norm_h_le hB hA hz h0 h01 hnA hnB hy2
  have hC1 := imhH_pos hτ h0
  have hL := Lext_pos hτ h0 h'
  have hae := ae_dist_of_infDist (F := F) hz.2.1
  set E := z.re
  have hτi : 1 ≤ τ⁻¹ := (one_le_inv₀ hτ).mpr hτ1
  -- the point `h_E`
  obtain ⟨hUA, hDp, -, hmt, habs⟩ := hReal_mem_DomPlus hB hA hF (c := imhH τ τ₀) h' hae
    fun η hη hη1 => (hglob _ (by rw [zpt_im]; exact hη)).trans (by
      have := norm_zpt_le E η
      rw [abs_of_pos hη] at this
      have hE1 : |E| ≤ τ⁻¹ := hz.1
      unfold imhH; gcongr; linarith)
  have hsub := Ioo_subset_DomPlus hB hA hF h' hae (by positivity) hglob
  obtain ⟨hM0, hR0⟩ := interval_in_D_cx hB hA h' (hsub.trans fun h hh => hh.1)
  rw [hmt] at hR0
  set hE := hReal p A F E with hhE
  set mE : ℂ := (mReal p n F E : ℂ) with hmE
  set L := Lext τ τ₀ τ' with hLdef
  have hR0' : ‖Rof A mE‖ ≤ L := by
    refine hR0.trans ?_
    rw [hLdef, Lext]; gcongr
  have hUM : IsUnit (cx B + ((z - (hE : ℂ)) - z) • (1 : Matrix p p ℂ)) := by
    have := (mem_admD_iff.mp hDp.1).1
    rwa [show (z - (hE : ℂ)) - z = 0 - (hE : ℂ) by ring]
  have hM0' : ‖Mof B z (z - (hE : ℂ))‖ ≤ τ'⁻¹ := by
    have e : Mof B z (z - (hE : ℂ)) = (cx B - (hE : ℂ) • (1 : Matrix p p ℂ))⁻¹ := by
      rw [Mof, show (z - (hE : ℂ)) - z = -(hE : ℂ) by ring, neg_smul, ← sub_eq_add_neg]
    rw [e]; exact hM0
  -- `|m(z) - m(E)|`
  have hmsub : ‖mdet B A z - mE‖ ≤ τ₀⁻¹ * z.im / τ' ^ 2 := by
    have h := norm_mdet_sub_le hF h' hae hη
    rw [zpt_re_im] at h
    refine h.trans ?_
    gcongr; exact hy2
  have hm := (mdet_spec hB hA hη).1
  have hUR := isUnit_one_add_smul hA hm
  have hν1 : z.im * (2 * L) ≤ τ₀ ^ 2 * τ' ^ 2 := by
    rw [← le_div_iff₀ (by positivity)]
    exact hν.trans (min_le_left _ _)
  have hν2 : z.im * (2 + 4 * (τ₀ ^ 3)⁻¹ * L ^ 2 * (τ' ^ 2)⁻¹) ≤ τ' := by
    rw [← le_div_iff₀ (by positivity)]
    exact hν.trans (min_le_right _ _)
  have hR : ‖Rof A (mdet B A z)‖ ≤ 2 * L := by
    have e : Rof A (mdet B A z) - Rof A mE =
        (mE - mdet B A z) • (Rof A (mdet B A z) * (cx A * Rof A mE)) := by
      rw [Rof_sub hUR hUA, mul_assoc]
    refine (norm_le_two_mul_of_resolvent (w := τ₀⁻¹ * L) e ?_ ?_).trans (by linarith)
    · exact (norm_mul_le _ _).trans (by gcongr)
    · rw [norm_sub_rev]
      calc _ ≤ τ₀⁻¹ * z.im / τ' ^ 2 * (τ₀⁻¹ * L) := by gcongr
        _ = z.im * (2 * L) / (2 * (τ₀ ^ 2 * τ' ^ 2)) := by field_simp
        _ ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
  -- `|h(z) - h_E| ≤ τ'/2`
  have hhsub : ‖hdet B A z - (hE : ℂ)‖ ≤ τ' / 2 := by
    have hrE : (hE : ℂ) = E - phi A mE := by
      rw [hhE, hReal, hmE, phi_ofReal]; push_cast; rfl
    have hn : (Fintype.card n : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have h2 : ‖Sfac2 A (mdet B A z) mE‖ ≤ τ₀⁻¹ * (2 * L) * τ₀⁻¹ * L := by
      refine (norm_ninv_trace_le' (n := n) _).trans ?_
      rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]
      refine (norm_mul_le _ _).trans ?_
      gcongr
      refine (norm_mul_le _ _).trans ?_
      gcongr
      refine (norm_mul_le _ _).trans ?_
      gcongr
    have h3 : ‖phi A (mdet B A z) - phi A mE‖ ≤
        τ₀⁻¹ * z.im / τ' ^ 2 * (τ₀⁻¹ * (2 * L) * τ₀⁻¹ * L) := by
      rw [phi_sub hUR hUA, norm_mul, norm_sub_rev]
      exact mul_le_mul hmsub h2 (norm_nonneg _) (by positivity)
    have e : hdet B A z - (hE : ℂ) = (z - E) - (phi A (mdet B A z) - phi A mE) := by
      rw [hrE, hdet]; ring
    have h4 : ‖z - E‖ = z.im := by
      have := zpt_sub z.re z.im
      rwa [zpt_re_im, abs_of_pos hη] at this
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [h4]
    calc _ ≤ z.im + τ₀⁻¹ * z.im / τ' ^ 2 * (τ₀⁻¹ * (2 * L) * τ₀⁻¹ * L) := by gcongr
      _ = z.im * (2 + 4 * (τ₀ ^ 3)⁻¹ * L ^ 2 * (τ' ^ 2)⁻¹) / 2 := by field_simp; ring
      _ ≤ τ' / 2 := by gcongr
  have hM : ‖Mof B z (phi A (mdet B A z))‖ ≤ 2 * τ'⁻¹ := by
    have e := Mof_sub (w := z) (isUnit_M hB hA hη) hUM
    have e2 : z - (hE : ℂ) - phi A (mdet B A z) = hdet B A z - (hE : ℂ) := by rw [hdet]; ring
    rw [e2] at e
    refine (norm_le_two_mul_of_resolvent e hM0' ?_).trans (by linarith)
    calc _ ≤ τ' / 2 * τ'⁻¹ := by gcongr
      _ = 1 / 2 := by field_simp
  have k1 := two_le_inv_nuExt hτ h0 h'
  have k2 := two_Lext_le_inv_nuExt hτ h0 h01 h' h1'
  have k3 := le_Kext hτ h0 h01 h' h1'
  have k4 : 1 ≤ τ₀⁻¹ := (one_le_inv₀ h0).mpr h01
  have k5 : (nuExt τ τ₀ τ')⁻¹ ≤ (nuExt τ τ₀ τ')⁻¹ * τ₀⁻¹ :=
    le_mul_of_one_le_right (inv_pos.mpr (nuExt_pos hτ h0 h')).le k4
  have k6 := inv_pos.mpr (nuExt_pos hτ h0 h')
  rw [div_eq_mul_inv] at k1
  linarith

/-- On the exterior domain, bound `‖M‖ + ‖R‖` and compare Im m and Im h with Im z.
The constants depend only on the domain, matrix norm and two-sided aspect ratio bounds. -/
theorem bulk_ext_bounds_ii (hB : Bᵀ = B) (hA : Aᵀ = A) (hF : IsLimitLaw B A F) {τ τ₀ τ' : ℝ}
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (h0 : 0 < τ₀) (h01 : τ₀ ≤ 1) (h' : 0 < τ') (h1' : τ' ≤ 1)
    (hnA : ‖cx A‖ ≤ τ₀⁻¹) (hnB : ‖cx B‖ ≤ τ₀⁻¹)
    (hy1 : τ₀ ≤ (Fintype.card p : ℝ) / Fintype.card n)
    (hy2 : (Fintype.card p : ℝ) / Fintype.card n ≤ τ₀⁻¹) :
    ∀ z ∈ ThetaOut F τ τ',
      ‖Mof B z (phi A (mdet B A z))‖ + ‖Rof A (mdet B A z)‖ ≤ Kext τ τ₀ τ' ∧
      (z.im ≤ (z - phi A (mdet B A z)).im ∧
        (z - phi A (mdet B A z)).im ≤ (τ₀⁻¹ + imhH τ τ₀) ^ 2 / τ' ^ 2 * z.im) ∧
      (τ₀ / (τ₀⁻¹ + imhH τ τ₀) ^ 2 * z.im ≤ (mdet B A z).im ∧
        (mdet B A z).im ≤ τ₀⁻¹ / τ' ^ 2 * z.im) := fun _ hz =>
  ⟨ext_norm_bounds hB hA hF hτ hτ1 h0 h01 h' h1' hnA hnB hy1 hy2 hz,
    ext_im_bounds hB hA hF hτ h0 h01 h' hnA hnB hy1 hy2 hz⟩

end Bounds
end AnisotropicLocalLaws
