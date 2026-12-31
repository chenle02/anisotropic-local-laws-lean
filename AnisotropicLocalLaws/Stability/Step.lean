import AnisotropicLocalLaws.Stability.Remarks

/-! # One-step stability from a determinant bound

`stabStepEps` defines a residual threshold, and `stab_next_bounds` controls the next grid point.
`stab_local_of_D` gives a local error bound from a determinant lower bound.
`stab_gStep_of_D` proves the corresponding one-step stability implication.
-/

open MeasureTheory Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

/-- A residual threshold for one-step stability within the fixed perturbation radius. -/
noncomputable def stabStepEps (τ₀ T ϑ cD : ℝ) : ℝ :=
  min (descEps τ₀ T ϑ cD) (min 1 (descLam τ₀ ϑ cD / (2 * max 1 (4 / cD))))

theorem stabStepEps_pos {τ₀ T ϑ cD : ℝ} (h0 : 0 < τ₀) (hT : 0 ≤ T)
    (hϑ : 0 < ϑ) (hϑ1 : ϑ ≤ 1) (hcD : 0 < cD) : 0 < stabStepEps τ₀ T ϑ cD := by
  have hC : 0 < max 1 (4 / cD) := lt_of_lt_of_le one_pos (le_max_left _ _)
  exact lt_min (descEps_pos h0 hT hϑ hϑ1 hcD)
    (lt_min one_pos (div_pos (descLam_pos h0 hϑ hϑ1 hcD) (by positivity)))

/-- Below height one, the next higher grid point stays in the domain, is at distance
at most the mesh, and has a height-normalized distance at most N⁻³. -/
theorem stab_next_bounds {τ : ℝ} {S : ℕ → Set ℂ} {N : ℕ} {z : ℂ}
    (D : SegDomAt τ S N) (hN : 1 ≤ N) (hNtop : 1 + mesh N ≤ τ⁻¹)
    (hz : z ∈ S N) (hz1 : z.im < 1) : nextPt N z ∈ S N ∧
      z.im < (nextPt N z).im ∧ ‖z - nextPt N z‖ ≤ mesh N ∧
      ‖z - nextPt N z‖ * (z.im⁻¹ * (nextPt N z).im⁻¹) ≤ (N : ℝ) ^ (-3 : ℝ) := by
  have hp := D.im_pos hN hz
  obtain ⟨h1, h2⟩ := nextIm_spec (mesh_pos hN) hp.le
  have hm : nextPt N z ∈ S N := D.vert z hz _ h1.le (by linarith)
  have hp' := D.im_pos hN hm
  have hd : ‖z - nextPt N z‖ ≤ mesh N := by
    rw [norm_sub_of_re_eq (z := z) (w := nextPt N z) rfl, abs_sub_comm]
    change |nextIm (mesh N) z.im - z.im| ≤ mesh N
    rw [abs_of_pos (sub_pos.mpr h1)]
    linarith
  refine ⟨hm, h1, hd, ?_⟩
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hi : z.im⁻¹ ≤ (N : ℝ) := inv_le_of_inv_le₀ hn (D.im_inv z hz)
  have hi' : (nextPt N z).im⁻¹ ≤ (N : ℝ) := inv_le_of_inv_le₀ hn (D.im_inv _ hm)
  calc _ ≤ mesh N * ((N : ℝ) * N) := by
        exact mul_le_mul hd (mul_le_mul hi hi' (inv_nonneg.mpr hp'.le) hn.le)
          (mul_nonneg (inv_nonneg.mpr hp.le) (inv_nonneg.mpr hp'.le)) (mesh_pos hN).le
    _ = (N : ℝ) ^ (-3 : ℝ) := by
      have e : (N : ℝ) * N = (N : ℝ) ^ (2 : ℝ) := by norm_cast; ring
      rw [e, mesh, ← Real.rpow_add hn]
      norm_num

section Det
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  [Nonempty p] [Nonempty n] {B : Matrix p p ℝ} {A : Matrix n n ℝ} {τ₀ : ℝ}

/-- A determinant lower bound and a sufficiently close approximate solution give
`|u - m(z)| ≤ 2δ/cD` from a residual bound at z. -/
theorem stab_local_of_D {ϑ cD : ℝ} (hB : Bᵀ = B) (hA : Aᵀ = A) (h0 : 0 < τ₀)
    (h01 : τ₀ ≤ 1) (hnA : ‖cx A‖ ≤ τ₀⁻¹)
    (hy2 : (Fintype.card p : ℝ) / Fintype.card n ≤ τ₀⁻¹)
    (hϑ : 0 < ϑ) (hϑ1 : ϑ ≤ 1) (hcD : 0 < cD) {z u : ℂ} {δ : ℝ}
    (hz : 0 < z.im)
    (hMR : ‖Mof B z (phi A (mdet B A z))‖ + ‖Rof A (mdet B A z)‖ ≤ ϑ⁻¹)
    (hD : cD ≤ ‖1 - Sfac1 B A z (mdet B A z) (mdet B A z) * Sfac2 A (mdet B A z) (mdet B A z)‖)
    (hres : ‖Resid B A u z‖ ≤ δ) (hsmall : ‖u - mdet B A z‖ ≤ descLam τ₀ ϑ cD) :
    ‖u - mdet B A z‖ ≤ 2 * δ / cD := by
  obtain ⟨hL1, hL4, hLτ⟩ := descL_ge (τ₀ := τ₀) hϑ hϑ1
  have hLp : 0 < descL τ₀ ϑ := lt_of_lt_of_le one_pos hL1
  have hcn : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  obtain ⟨k1, k2, k3, -⟩ := perturbation_bounds hB hA hz h0 h01 hnA hϑ hϑ1 hMR
    (hsmall.trans (min_le_left _ _))
  have hs := mdet_spec hB hA hz
  have h5 : ϑ⁻¹ ≤ 4 / ϑ := by rw [div_eq_mul_inv]; linarith [inv_pos.mpr hϑ]
  refine point_fact hL1 hcD hs.2 k1 (isUnit_one_add_smul hA hs.1) k2
    (isUnit_Mof_of_im hB hA hz hs.1) ?_ ?_ ?_ ?_ (hnA.trans hLτ) ?_ hD hres ?_ hsmall
  · linarith [norm_nonneg (Rof A u)]
  · linarith [norm_nonneg (Rof A (mdet B A z))]
  · linarith [norm_nonneg (Mof B z (phi A u))]
  · linarith [norm_nonneg (Mof B z (phi A (mdet B A z)))]
  · exact ((div_le_iff₀ hcn).mp hy2).trans (mul_le_mul_of_nonneg_right hLτ hcn.le)
  · calc 2 * descL τ₀ ϑ ^ 12 * descLam τ₀ ϑ cD
        ≤ 2 * descL τ₀ ϑ ^ 12 * (cD / (4 * descL τ₀ ϑ ^ 12)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = cD / 2 := by field_simp; ring

/-- Resolvent norm and determinant lower bounds, with the explicit size conditions,
give one-step stability with g = 1 and constant `max(1, 4/cD)`. -/
theorem stab_gStep_of_D {τ ϑ cD : ℝ} (hB : Bᵀ = B) (hA : Aᵀ = A) (h0 : 0 < τ₀)
    (h01 : τ₀ ≤ 1) (hnA : ‖cx A‖ ≤ τ₀⁻¹) (hnB : ‖cx B‖ ≤ τ₀⁻¹)
    (hy1 : τ₀ ≤ (Fintype.card p : ℝ) / Fintype.card n)
    (hy2 : (Fintype.card p : ℝ) / Fintype.card n ≤ τ₀⁻¹) (hτ : 0 < τ)
    {S : ℕ → Set ℂ} {N : ℕ} (hN : 1 ≤ N) (hNtop : 1 + mesh N ≤ τ⁻¹) (D : SegDomAt τ S N)
    (hϑ : 0 < ϑ) (hϑ1 : ϑ ≤ 1) (hcD : 0 < cD)
    (hMR : ∀ w ∈ S N, ‖Mof B w (phi A (mdet B A w))‖ + ‖Rof A (mdet B A w)‖ ≤ ϑ⁻¹)
    (hD : ∀ w ∈ S N, cD ≤ ‖1 - Sfac1 B A w (mdet B A w) (mdet B A w) *
      Sfac2 A (mdet B A w) (mdet B A w)‖)
    (hlog : (Real.log N)⁻¹ ≤ stabStepEps τ₀ (2 * τ⁻¹) ϑ cD)
    (hN3 : 2 * τ₀⁻¹ * (N : ℝ) ^ (-3 : ℝ) ≤ descLam τ₀ ϑ cD / 2) :
    GStepAt B A S N (fun _ => 1) (max 1 (4 / cD)) := by
  intro u hu δ hδ z hz hres hnext
  have hzim := D.im_pos hN hz
  have hy0 : 0 < (Fintype.card p : ℝ) / Fintype.card n := h0.trans_le hy1
  have hδ0 : 0 ≤ δ z := (Real.rpow_nonneg (Nat.cast_nonneg N) _).trans (hδ.1 z hz).1
  have hlogD : (Real.log N)⁻¹ ≤ descEps τ₀ (2 * τ⁻¹) ϑ cD := hlog.trans (min_le_left _ _)
  have hlog1 : (Real.log N)⁻¹ ≤ 1 := hlog.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hlogC : (Real.log N)⁻¹ ≤ descLam τ₀ ϑ cD / (2 * max 1 (4 / cD)) :=
    hlog.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hC : 0 < max 1 (4 / cD) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hsmall : ‖u z - mdet B A z‖ ≤ descLam τ₀ ϑ cD := by
    by_cases hz1 : z.im < 1
    · obtain ⟨hw, hdown, _, hgap⟩ := stab_next_bounds D hN hNtop hz hz1
      have hwp := D.im_pos hN hw
      have hδw : 0 ≤ δ (nextPt N z) :=
        (Real.rpow_nonneg (Nat.cast_nonneg N) _).trans (hδ.1 _ hw).1
      have hprev : ‖u (nextPt N z) - mdet B A (nextPt N z)‖ ≤ descLam τ₀ ϑ cD / 2 := by
        calc _ ≤ max 1 (4 / cD) * δ (nextPt N z) / (1 + √(δ (nextPt N z))) := hnext hz1
          _ ≤ max 1 (4 / cD) * δ (nextPt N z) := div_le_self (by positivity) (by linarith [Real.sqrt_nonneg (δ (nextPt N z))])
          _ ≤ max 1 (4 / cD) * (descLam τ₀ ϑ cD / (2 * max 1 (4 / cD))) :=
            mul_le_mul_of_nonneg_left ((hδ.1 _ hw).2.trans hlogC) hC.le
          _ = descLam τ₀ ϑ cD / 2 := by field_simp
      have k1 := hu.lip_vert hy0.le (show z.re = (nextPt N z).re from rfl) hzim hdown.le
      have k2 := mdet_lip hB hA hzim hwp
      have k3 : (Fintype.card p : ℝ) / Fintype.card n *
          (‖z - nextPt N z‖ * (z.im⁻¹ * (nextPt N z).im⁻¹)) ≤
          τ₀⁻¹ * (N : ℝ) ^ (-3 : ℝ) :=
        mul_le_mul hy2 hgap (by positivity) (inv_nonneg.mpr h0.le)
      have e : u z - mdet B A z = (u (nextPt N z) - mdet B A (nextPt N z)) +
          (u z - u (nextPt N z)) - (mdet B A z - mdet B A (nextPt N z)) := by ring
      rw [e]
      have t1 := norm_sub_le ((u (nextPt N z) - mdet B A (nextPt N z)) +
        (u z - u (nextPt N z))) (mdet B A z - mdet B A (nextPt N z))
      have t2 := norm_add_le (u (nextPt N z) - mdet B A (nextPt N z)) (u z - u (nextPt N z))
      linarith
    · have hT : ‖z‖ ≤ 2 * τ⁻¹ := by
        have h := Complex.norm_le_abs_re_add_abs_im z
        rw [abs_of_pos hzim] at h
        linarith [D.re_le z hz, D.high z hz]
      have h1 := top_stab hB hA h0 hnA hnB hy1 hy2 hu (not_lt.mp hz1) hT hres.2.2
        (((hδ.1 z hz).2.trans hlogD).trans ((min_le_left _ _).trans (min_le_left _ _)))
      have hA0 := topA_pos h0 (show 0 ≤ 2 * τ⁻¹ by positivity)
      have he : δ z ≤ descLam τ₀ ϑ cD * topA τ₀ (2 * τ⁻¹) / (2 * τ₀⁻¹) :=
        ((hδ.1 z hz).2.trans hlogD).trans ((min_le_left _ _).trans (min_le_right _ _))
      calc _ ≤ 2 * τ₀⁻¹ / topA τ₀ (2 * τ⁻¹) * δ z := h1
        _ ≤ 2 * τ₀⁻¹ / topA τ₀ (2 * τ⁻¹) *
            (descLam τ₀ ϑ cD * topA τ₀ (2 * τ⁻¹) / (2 * τ₀⁻¹)) :=
          mul_le_mul_of_nonneg_left he (by positivity)
        _ = descLam τ₀ ϑ cD := by
          have hnz : topA τ₀ (2 / τ) ≠ 0 := by simpa only [div_eq_mul_inv] using hA0.ne'
          field_simp [hnz]
  have hp := stab_local_of_D hB hA h0 h01 hnA hy2 hϑ hϑ1 hcD hzim
    (hMR z hz) (hD z hz) hres.2.2 hsmall
  have hk := stab_one_of_descent hcD hδ0 ((hδ.1 z hz).2.trans hlog1) hp
  exact hk.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ0) (by positivity))

end Det
end AnisotropicLocalLaws
