import AnisotropicLocalLaws.Dyson.EdgeNextStep

/-! # Stability propagation with a selected edge root

`edgeStep_step_selected` transfers a stability estimate from the next vertical mesh point
near a regular edge. Its hypotheses control the residual, coordinate movements,
perturbation radius, and selected root in the strong separation regime.
-/

open MeasureTheory Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

/-- Near an edge, a next-point stability estimate, a residual bound, and a selected
root at the next point imply the current stability estimate with the same constant. -/
theorem edgeStep_step_selected {p n : Type*} [Fintype p] [Fintype n]
    [DecidableEq p] [DecidableEq n] {B : Matrix p p ℝ} {A : Matrix n n ℝ}
    {τ₀ τ e he : ℝ} (H : EdgeData B A τ₀ τ e he)
    {ψ : ℂ → ℂ} (hψ : IsEdgeChart B A τ₀ τ e he ψ)
    {S : ℕ → Set ℂ} {N : ℕ} (D : SegDomAt τ S N)
    (hN : 1 ≤ N) (hNtop : 1 + mesh N ≤ τ⁻¹)
    {u : ℂ → ℂ} (hu : IsStieltjesOf ((Fintype.card p : ℝ) / Fintype.card n) u)
    {δ : ℂ → ℝ} (hδ : AdmOn (S N) N δ) {z : ℂ} (hz : z ∈ S N) (hz1 : z.im < 1)
    (hnear : ‖z - e‖ < edgeTau τ₀ τ / 8)
    (hnear₁ : ‖nextPt N z - e‖ < edgeTau τ₀ τ / 8)
    (hlog : edgeC0 τ₀ τ * √((Real.log N)⁻¹) ≤ edgeLam τ₀ τ / 2)
    (hgap : 2 * τ₀⁻¹ * (N : ℝ) ^ (-3 : ℝ) ≤ edgeLam τ₀ τ / 2)
    (hlogδ : (Real.log N)⁻¹ ≤ τ₀ / (4 * edgeL τ₀ τ))
    (hlog1 : (Real.log N)⁻¹ ≤ 1)
    (hmove : 4 * edgeLawEps τ₀ τ τ₀⁻¹ N ≤
      ‖ψ (z - phi A (mdet B A z))‖)
    (hres : ResidLe B A (u z) z (δ z))
    (hnext : ‖u (nextPt N z) - mdet B A (nextPt N z)‖ ≤
      edgeC0 τ₀ τ * δ (nextPt N z) /
        (√(|(nextPt N z).re - e| + (nextPt N z).im) + √(δ (nextPt N z))))
    (hroot : 4 * (stabGam τ₀ τ * δ z) ≤ ‖ψ (z - phi A (mdet B A z))‖ ^ 2 →
      ‖ψ (nextPt N z - phi A (u (nextPt N z))) -
        ψ (nextPt N z - phi A (mdet B A (nextPt N z)))‖ <
          ‖ψ (nextPt N z - phi A (mdet B A (nextPt N z)))‖ / 4) :
    ‖u z - mdet B A z‖ ≤ edgeC0 τ₀ τ * δ z /
      (√(|z.re - e| + z.im) + √(δ z)) := by
  obtain ⟨hp, hn⟩ := H.nonempty
  have hC : 0 ≤ edgeC0 τ₀ τ := zero_le_one.trans (le_max_left _ _)
  have hzim := D.im_pos hN hz
  obtain ⟨hw, hdown, hdist, hstep⟩ := edgeStep_next_bounds D hN hNtop hz hz1
  have hwp := D.im_pos hN hw
  have hmass := H.tau0_pos.trans_le H.aspect_low
  have hδpos : 0 < δ z :=
    (Real.rpow_pos_of_pos (by exact_mod_cast hN) _).trans_le (hδ.1 z hz).1
  have hδw : 0 < δ (nextPt N z) :=
    (Real.rpow_pos_of_pos (by exact_mod_cast hN) _).trans_le (hδ.1 _ hw).1
  have hsmall := edgeStep_radius_from_next H.symm_B H.symm_A H.tau0_pos H.aspect_up
    D hN hNtop hu hδ hz hz1 (g := fun w => √(|w.re - e| + w.im))
      (Real.sqrt_nonneg _) hC hlog hgap hnext
  have hsmall₁ : ‖u (nextPt N z) - mdet B A (nextPt N z)‖ ≤ edgeLam τ₀ τ := by
    have hs : 0 < √(δ (nextPt N z)) := Real.sqrt_pos.mpr hδw
    calc _ ≤ edgeC0 τ₀ τ * δ (nextPt N z) /
        (√(|(nextPt N z).re - e| + (nextPt N z).im) + √(δ (nextPt N z))) := hnext
      _ ≤ edgeC0 τ₀ τ * √(δ (nextPt N z)) := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [Real.sq_sqrt hδw.le,
          mul_nonneg hC (mul_nonneg (Real.sqrt_nonneg (|(nextPt N z).re - e| + (nextPt N z).im)) hs.le)]
      _ ≤ edgeC0 τ₀ τ * √((Real.log N)⁻¹) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hδ.1 _ hw).2) hC
      _ ≤ edgeLam τ₀ τ := by linarith [edgeLam_pos H.tau0_pos H.tau_pos]
  obtain ⟨hquad, hchi, -⟩ := H.edge_quadratic hψ hzim hnear
    (hu.im_pos hmass hzim) hsmall hres.2.2 ((hδ.1 z hz).2.trans hlogδ)
  have hΓ : edgeGam τ₀ τ ≤ stabGam τ₀ τ := (le_max_left _ _).trans (le_max_left _ _)
  have hc8 : 8 * τ₀⁻¹ / τ ^ 2 ≤ stabC8 τ₀ τ := le_max_left _ _
  have hc80 : 0 ≤ stabC8 τ₀ τ := zero_le_one.trans (le_max_right _ _)
  have hquad' := hquad.trans (mul_le_mul_of_nonneg_right hΓ hδpos.le)
  have hchi' : ‖u z - mdet B A z‖ ≤ stabC8 τ₀ τ *
      ‖ψ (z - phi A (u z)) - ψ (z - phi A (mdet B A z))‖ + δ z := by
    have := mul_le_mul_of_nonneg_right hc8
      (norm_nonneg (ψ (z - phi A (u z)) - ψ (z - phi A (mdet B A z))))
    linarith
  have hcS := stabCS_pos H.tau0_pos H.tau_pos
  have hQ := (H.Q_size hψ hzim (hnear.trans (by linarith [edgeTau_pos H.tau0_pos H.tau_pos]))).2.2.1
  have hg : 0 < √(|z.re - e| + z.im) := Real.sqrt_pos.mpr (by linarith [abs_nonneg (z.re - e)])
  have hq : 0 < ‖ψ (z - phi A (mdet B A z))‖ := (mul_pos hcS hg).trans_le hQ
  have hgq : √(|z.re - e| + z.im) ≤
      (stabCS τ₀ τ)⁻¹ * ‖ψ (z - phi A (mdet B A z))‖ := by
    rw [inv_mul_eq_div, le_div_iff₀ hcS, mul_comm]
    exact hQ
  have hB : √(|z.re - e| + z.im) + √(δ z) ≤ stabBg τ + 1 := by
    have hwidth : |z.re - e| ≤ 1 := by
      have hre : |z.re - e| ≤ ‖z - (e : ℂ)‖ := by simpa using Complex.abs_re_le_norm (z - (e : ℂ))
      have hT := edgeTau_le H.tau0_pos H.tau_pos H.tau_le
      linarith [H.tau_le]
    have hgB : √(|z.re - e| + z.im) ≤ stabBg τ := by
      apply Real.sqrt_le_sqrt
      linarith [D.high z hz]
    have hδ1 : √(δ z) ≤ 1 := Real.sqrt_le_one.mpr ((hδ.1 z hz).2.trans hlog1)
    linarith
  have hPmove : ‖ψ (z - phi A (u z)) - ψ (nextPt N z - phi A (u (nextPt N z)))‖ ≤
      edgeLawEps τ₀ τ τ₀⁻¹ N := by
    refine (H.P_move hψ hwp hnear₁ hsmall₁ hzim hnear hsmall).trans ?_
    have huMove := hu.lip_vert hmass.le (show z.re = (nextPt N z).re from rfl) hzim hdown.le
    have hbound : ‖u z - u (nextPt N z)‖ ≤ τ₀⁻¹ * (N : ℝ) ^ (-3 : ℝ) :=
      huMove.trans (mul_le_mul H.aspect_up hstep (by positivity) (inv_nonneg.mpr H.tau0_pos.le))
    have := mul_le_mul_of_nonneg_left hbound (edgeCphi_pos H.tau0_pos H.tau_pos).le
    unfold edgeLawEps
    linarith
  have hQmove : ‖ψ (z - phi A (mdet B A z)) - ψ (nextPt N z - phi A (mdet B A (nextPt N z)))‖ ≤
      edgeLawEps τ₀ τ τ₀⁻¹ N := by
    refine (H.P_move hψ hwp hnear₁ (by simpa using (edgeLam_pos H.tau0_pos H.tau_pos).le)
      hzim hnear (by simpa using (edgeLam_pos H.tau0_pos H.tau_pos).le)).trans ?_
    have hmMove := mdet_lip H.symm_B H.symm_A hzim hwp
    have hbound : ‖mdet B A z - mdet B A (nextPt N z)‖ ≤ τ₀⁻¹ * (N : ℝ) ^ (-3 : ℝ) :=
      hmMove.trans (mul_le_mul H.aspect_up hstep (by positivity) (inv_nonneg.mpr H.tau0_pos.le))
    have := mul_le_mul_of_nonneg_left hbound (edgeCphi_pos H.tau0_pos H.tau_pos).le
    unfold edgeLawEps
    linarith
  have hbranch : 4 * (stabGam τ₀ τ * δ z) ≤ ‖ψ (z - phi A (mdet B A z))‖ ^ 2 →
      ‖ψ (z - phi A (u z)) - ψ (z - phi A (mdet B A z))‖ <
        7 * ‖ψ (z - phi A (mdet B A z))‖ / 4 := by
    intro hs
    have hr := (edgeStep_root_from_move hq hquad' hs (hroot hs) hPmove hQmove hmove).1
    linarith
  have hfin := edgeStep_bound_of_branch hδpos hg.le (stabGam_ge τ₀ τ) hc80
    (inv_nonneg.mpr hcS.le) (by unfold stabBg; positivity) hq hgq hB hquad' hchi' hbranch
  refine hfin.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hδpos.le) (by positivity))
  have hCD := edgeCD_pos H.tau0_pos H.tau_pos
  have hBg : 0 ≤ stabBg τ + 1 := by unfold stabBg; positivity
  have hbase := le_max_right (1 : ℝ)
    ((stabC8 τ₀ τ * stabGam τ₀ τ * ((stabCS τ₀ τ)⁻¹ + 1) +
      stabC8 τ₀ τ * (2 + √5) * √(stabGam τ₀ τ) * (2 * (stabCS τ₀ τ)⁻¹ * √(stabGam τ₀ τ) + 1) +
      2 * (stabBg τ + 1)) + 2 / edgeCD τ₀ τ * (stabBg τ + 1))
  change _ ≤ edgeC0 τ₀ τ
  exact (le_add_of_nonneg_right (mul_nonneg (div_nonneg (by norm_num) hCD.le) hBg)).trans hbase

end AnisotropicLocalLaws
