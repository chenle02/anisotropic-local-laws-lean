import AnisotropicLocalLaws.Stability.Definition

/-! # Stability along a vertical grid

`SegDomAt` specifies vertical domains with heights at least N⁻¹.
`top_stab` controls the scalar error at height at least one.
`descent_core` propagates this bound along a vertical sequence with a determinant lower bound.
`gStableAt_of_D` gives stability with g = 1 under explicit size and deterministic bounds.
-/

open Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

/-! ### The domain and the grid -/

/-- At size N, heights lie between N⁻¹ and τ⁻¹, real parts have modulus at most τ⁻¹,
and every point directly above a domain point up to height τ⁻¹ also belongs to the domain. -/
structure SegDomAt (τ : ℝ) (S : ℕ → Set ℂ) (N : ℕ) : Prop where
  im_inv : ∀ z ∈ S N, (N : ℝ)⁻¹ ≤ z.im
  high : ∀ z ∈ S N, z.im ≤ τ⁻¹
  re_le : ∀ z ∈ S N, |z.re| ≤ τ⁻¹
  vert : ∀ z ∈ S N, ∀ η' : ℝ, z.im ≤ η' → η' ≤ τ⁻¹ → (⟨z.re, η'⟩ : ℂ) ∈ S N

/-- The grid of `𝓛(z)`: the multiples of `N⁻⁵` in `(η, τ⁻¹]`, downwards, then `z`. -/
noncomputable def segPt (τ : ℝ) (N : ℕ) (z : ℂ) (j : ℕ) : ℂ :=
  ⟨z.re, gridIm (mesh N) τ⁻¹ z.im j⟩

/-- The number of steps of the grid. -/
noncomputable def segJ (τ : ℝ) (N : ℕ) (z : ℂ) : ℕ := gridJ (mesh N) τ⁻¹ z.im

section Grid
variable {τ : ℝ} {S : ℕ → Set ℂ} {N : ℕ} {z : ℂ}

theorem SegDomAt.im_pos (D : SegDomAt τ S N) (hN : 1 ≤ N) (hz : z ∈ S N) : 0 < z.im :=
  lt_of_lt_of_le (inv_pos.mpr (by exact_mod_cast hN)) (D.im_inv z hz)

theorem segPt_mem (D : SegDomAt τ S N) (hN : 1 ≤ N) (hz : z ∈ S N) (j : ℕ) :
    segPt τ N z j ∈ S N := by
  have h := gridIm_mem (mesh_pos hN) (D.im_pos hN hz).le (D.high z hz) j
  exact D.vert z hz _ h.1 h.2

theorem segPt_last : segPt τ N z (segJ τ N z) = z :=
  Complex.ext rfl (gridIm_last _ _ _)

/-- The grid lies in `𝓛(z)`. -/
theorem segPt_mem_seg (D : SegDomAt τ S N) (hN : 1 ≤ N) (hz : z ∈ S N) (j : ℕ) :
    segPt τ N z j ∈ segSet τ S N z := by
  have h := gridIm_mem (mesh_pos hN) (D.im_pos hN hz).le (D.high z hz) j
  rcases gridIm_grid (mesh N) τ⁻¹ z.im j with h1 | h1
  · exact Or.inl (Complex.ext rfl h1)
  · exact Or.inr ⟨segPt_mem D hN hz j, rfl, h, h1⟩

theorem segPt_top (hN : 1 ≤ N) (hT : 1 + mesh N ≤ τ⁻¹) (hz0 : 0 ≤ z.im) :
    1 ≤ (segPt τ N z 0).im :=
  gridIm_top (mesh_pos hN) hz0 hT

theorem segPt_step (hN : 1 ≤ N) (hτ : 0 ≤ τ) (hz0 : 0 ≤ z.im) {j : ℕ} (hj : j < segJ τ N z) :
    (segPt τ N z (j + 1)).im < (segPt τ N z j).im ∧
      (segPt τ N z j).im - (segPt τ N z (j + 1)).im ≤ mesh N :=
  gridIm_step (mesh_pos hN) hz0 (inv_nonneg.mpr hτ) hj

/-- `|w_{j+1} - w_j|/(Im w_{j+1} Im w_j) ≤ N⁻³`. Only `Im w ≥ 1/N` is used. -/
theorem segPt_gap (D : SegDomAt τ S N) (hN : 1 ≤ N) (hτ : 0 ≤ τ) (hz : z ∈ S N) {j : ℕ}
    (hj : j < segJ τ N z) :
    ‖segPt τ N z (j + 1) - segPt τ N z j‖ *
      ((segPt τ N z (j + 1)).im⁻¹ * (segPt τ N z j).im⁻¹) ≤ (N : ℝ) ^ (-3 : ℝ) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨s1, s2⟩ := segPt_step hN hτ (D.im_pos hN hz).le hj
  have hi : ∀ i, (segPt τ N z i).im⁻¹ ≤ (N : ℝ) := fun i =>
    inv_le_of_inv_le₀ hn (D.im_inv _ (segPt_mem D hN hz i))
  have hp : ∀ i, 0 ≤ (segPt τ N z i).im⁻¹ := fun i =>
    inv_nonneg.mpr (D.im_pos hN (segPt_mem D hN hz i)).le
  have hd : ‖segPt τ N z (j + 1) - segPt τ N z j‖ ≤ mesh N := by
    rw [norm_sub_of_re_eq (z := segPt τ N z (j + 1)) (w := segPt τ N z j) rfl, abs_sub_comm,
      abs_of_pos (sub_pos.mpr s1)]
    exact s2
  calc _ ≤ mesh N * ((N : ℝ) * N) :=
        mul_le_mul hd (mul_le_mul (hi _) (hi _) (hp _) hn.le) (mul_nonneg (hp _) (hp _))
          (mesh_pos hN).le
    _ = (N : ℝ) ^ (-3 : ℝ) := by
        have e : (N : ℝ) * N = (N : ℝ) ^ (2 : ℝ) := by norm_cast; ring
        rw [e, mesh, ← Real.rpow_add hn]; norm_num

theorem segPt_norm (D : SegDomAt τ S N) (hN : 1 ≤ N) (hz : z ∈ S N) (j : ℕ) :
    ‖segPt τ N z j‖ ≤ 2 * τ⁻¹ := by
  have h1 := D.re_le _ (segPt_mem D hN hz j)
  have h2 := D.high _ (segPt_mem D hN hz j)
  have h3 := D.im_pos hN (segPt_mem D hN hz j)
  have h := Complex.norm_le_abs_re_add_abs_im (segPt τ N z j)
  rw [abs_of_pos h3] at h
  linarith

/-- An admissible error function does not decrease down the grid. -/
theorem AdmOn.grid_mono {δ : ℂ → ℝ} (hδ : AdmOn (S N) N δ) (D : SegDomAt τ S N) (hN : 1 ≤ N)
    (hτ : 0 ≤ τ) (hz : z ∈ S N) {j : ℕ} (hj : j < segJ τ N z) :
    δ (segPt τ N z j) ≤ δ (segPt τ N z (j + 1)) :=
  hδ.2 _ (segPt_mem D hN hz (j + 1)) _ (segPt_mem D hN hz j) rfl
    (segPt_step hN hτ (D.im_pos hN hz).le hj).1.le

end Grid

/-! ### The constants -/

/-- The bound `max(4/ϑ, τ₀⁻¹)` for resolvents, the matrix norm and the aspect ratio. -/
noncomputable def descL (τ₀ ϑ : ℝ) : ℝ := max (4 / ϑ) τ₀⁻¹

/-- A perturbation radius chosen to preserve the determinant lower bound. -/
noncomputable def descLam (τ₀ ϑ cD : ℝ) : ℝ :=
  min (τ₀ ^ 2 * ϑ ^ 3 / 4) (cD / (4 * descL τ₀ ϑ ^ 12))

/-- A lower bound for α at the top of the grid when `|w| ≤ T`. -/
noncomputable def topA (τ₀ T : ℝ) : ℝ :=
  τ₀ / (τ₀⁻¹ + T + τ₀⁻¹ * (min (1 / 2) (τ₀ / (4 * τ₀⁻¹)))⁻¹) ^ 2

/-- An upper threshold for residual errors in the initial estimate and descent. -/
noncomputable def descEps (τ₀ T ϑ cD : ℝ) : ℝ :=
  min (min (topA τ₀ T / 2) (descLam τ₀ ϑ cD * topA τ₀ T / (2 * τ₀⁻¹)))
    (cD * descLam τ₀ ϑ cD / 4)

section Const
variable {τ₀ T ϑ cD : ℝ}

theorem descL_ge (hϑ : 0 < ϑ) (hϑ1 : ϑ ≤ 1) :
    1 ≤ descL τ₀ ϑ ∧ 4 / ϑ ≤ descL τ₀ ϑ ∧ τ₀⁻¹ ≤ descL τ₀ ϑ := by
  have h1 : (1 : ℝ) ≤ 4 / ϑ := (le_div_iff₀ hϑ).mpr (by linarith)
  exact ⟨h1.trans (le_max_left _ _), le_max_left _ _, le_max_right _ _⟩

theorem descLam_pos (h0 : 0 < τ₀) (hϑ : 0 < ϑ) (hϑ1 : ϑ ≤ 1) (hcD : 0 < cD) :
    0 < descLam τ₀ ϑ cD := by
  have hL : 0 < descL τ₀ ϑ := lt_of_lt_of_le one_pos (descL_ge hϑ hϑ1).1
  exact lt_min (by positivity) (div_pos hcD (by positivity))

theorem topA_pos (h0 : 0 < τ₀) (hT : 0 ≤ T) : 0 < topA τ₀ T := by
  unfold topA
  positivity

theorem descEps_pos (h0 : 0 < τ₀) (hT : 0 ≤ T) (hϑ : 0 < ϑ) (hϑ1 : ϑ ≤ 1) (hcD : 0 < cD) :
    0 < descEps τ₀ T ϑ cD := by
  have h1 := topA_pos h0 hT
  have h2 := descLam_pos h0 hϑ hϑ1 hcD
  have h3 : 0 < τ₀⁻¹ := inv_pos.mpr h0
  unfold descEps
  exact lt_min (lt_min (by positivity) (by positivity)) (by positivity)

end Const

/-! ### Initial estimate and descent -/

section Det
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  [Nonempty p] [Nonempty n] {B : Matrix p p ℝ} {A : Matrix n n ℝ} {τ₀ : ℝ}

/-- For a Stieltjes transform u of mass p/n, at height at least one and `|w| ≤ T`,
a residual bound `δ ≤ topA τ₀ T / 2` gives `|u(w) - m(w)| ≤ 2τ₀⁻¹ δ / topA τ₀ T`
under the matrix norm and aspect ratio bounds. -/
theorem top_stab (hB : Bᵀ = B) (hA : Aᵀ = A) (h0 : 0 < τ₀) (hnA : ‖cx A‖ ≤ τ₀⁻¹)
    (hnB : ‖cx B‖ ≤ τ₀⁻¹) (hy1 : τ₀ ≤ (Fintype.card p : ℝ) / Fintype.card n)
    (hy2 : (Fintype.card p : ℝ) / Fintype.card n ≤ τ₀⁻¹) {u : ℂ → ℂ}
    (hu : IsStieltjesOf ((Fintype.card p : ℝ) / Fintype.card n) u) {w : ℂ} {δ T : ℝ}
    (hw : 1 ≤ w.im) (hT : ‖w‖ ≤ T) (hΔ : ‖Resid B A (u w) w‖ ≤ δ) (hδ : δ ≤ topA τ₀ T / 2) :
    ‖u w - mdet B A w‖ ≤ 2 * τ₀⁻¹ / topA τ₀ T * δ := by
  have hy0 : (0 : ℝ) < (Fintype.card p : ℝ) / Fintype.card n := h0.trans_le hy1
  have hw0 : 0 < w.im := by linarith
  have hm := isStieltjesOf_mdet hB hA
  have hT0 : 0 ≤ T := (norm_nonneg _).trans hT
  have hτi : 0 < τ₀⁻¹ := inv_pos.mpr h0
  have h3 : τ₀ * ((Fintype.card p : ℝ) / Fintype.card n) ≤ 1 := by
    calc τ₀ * ((Fintype.card p : ℝ) / Fintype.card n) ≤ τ₀ * τ₀⁻¹ :=
          mul_le_mul_of_nonneg_left hy2 h0.le
      _ = 1 := mul_inv_cancel₀ h0.ne'
  have hκ : ∀ {f : ℂ → ℂ}, IsStieltjesOf ((Fintype.card p : ℝ) / Fintype.card n) f →
      τ₀ * ‖f w‖ ^ 2 ≤ (f w).im := by
    intro f hf
    have h1 := hf.im_mul_norm_sq_le hy0.le hw0
    have h2 : 0 ≤ (f w).im := (hf.im_pos hy0 hw0).le
    calc τ₀ * ‖f w‖ ^ 2 ≤ τ₀ * (w.im * ‖f w‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sq_nonneg _) hw) h0.le
      _ ≤ τ₀ * ((Fintype.card p : ℝ) / Fintype.card n * (f w).im) :=
          mul_le_mul_of_nonneg_left h1 h0.le
      _ = τ₀ * ((Fintype.card p : ℝ) / Fintype.card n) * (f w).im := by ring
      _ ≤ 1 * (f w).im := mul_le_mul_of_nonneg_right h3 h2
      _ = _ := one_mul _
  have hY : ∀ {f : ℂ → ℂ}, IsStieltjesOf ((Fintype.card p : ℝ) / Fintype.card n) f →
      ‖f w‖ ≤ τ₀⁻¹ := fun hf =>
    (hf.norm_le hy0.le hw0).trans ((div_le_self hy0.le hw).trans hy2)
  have hX : 0 < ‖cx B‖ + ‖w‖ + τ₀⁻¹ * (min (1 / 2) (τ₀ / (4 * τ₀⁻¹)))⁻¹ := by positivity
  have hXD : ‖cx B‖ + ‖w‖ + τ₀⁻¹ * (min (1 / 2) (τ₀ / (4 * τ₀⁻¹)))⁻¹ ≤
      τ₀⁻¹ + T + τ₀⁻¹ * (min (1 / 2) (τ₀ / (4 * τ₀⁻¹)))⁻¹ := by linarith
  have ha0 : topA τ₀ T ≤ (Fintype.card n : ℝ)⁻¹ * ((Fintype.card p : ℝ) /
      (‖cx B‖ + ‖w‖ + τ₀⁻¹ * (min (1 / 2) (τ₀ / (4 * τ₀⁻¹)))⁻¹) ^ 2) := by
    have e : (Fintype.card n : ℝ)⁻¹ * ((Fintype.card p : ℝ) /
        (‖cx B‖ + ‖w‖ + τ₀⁻¹ * (min (1 / 2) (τ₀ / (4 * τ₀⁻¹)))⁻¹) ^ 2) =
        (Fintype.card p : ℝ) / Fintype.card n /
          (‖cx B‖ + ‖w‖ + τ₀⁻¹ * (min (1 / 2) (τ₀ / (4 * τ₀⁻¹)))⁻¹) ^ 2 := by ring
    rw [e, topA]
    exact div_le_div₀ hy0.le hy1 (pow_pos hX 2) (pow_le_pow_left₀ hX.le hXD 2)
  have hst := large_eta_stab_stieltjes hB hA hw (hu.im_pos hy0 hw0) (hm.im_pos hy0 hw0) h0 hτi
    hnA (hκ hu) (hκ hm) (hY hu) (hY hm) (mdet_spec hB hA hw0).2 hΔ (hδ.trans (by linarith))
  exact hst.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (by positivity) (topA_pos h0 hT0) ha0) ((norm_nonneg _).trans hΔ))

/-- Along a descending vertical sequence, sufficiently small residuals and grid gaps,
resolvent norm bounds and `|D| ≥ cD > 0` imply `|u(w_j) - m(w_j)| ≤ 2δ_j/cD`
for every point, starting from height at least one. -/
theorem descent_core {T ϑ cD s : ℝ} (hB : Bᵀ = B) (hA : Aᵀ = A) (h0 : 0 < τ₀) (h01 : τ₀ ≤ 1)
    (hnA : ‖cx A‖ ≤ τ₀⁻¹) (hnB : ‖cx B‖ ≤ τ₀⁻¹)
    (hy1 : τ₀ ≤ (Fintype.card p : ℝ) / Fintype.card n)
    (hy2 : (Fintype.card p : ℝ) / Fintype.card n ≤ τ₀⁻¹) {u : ℂ → ℂ}
    (hu : IsStieltjesOf ((Fintype.card p : ℝ) / Fintype.card n) u)
    (w : ℕ → ℂ) (δ : ℕ → ℝ) (J : ℕ)
    (hwim : ∀ j ≤ J, 0 < (w j).im) (hre : ∀ j < J, (w (j + 1)).re = (w j).re)
    (hdown : ∀ j < J, (w (j + 1)).im ≤ (w j).im) (htop : 1 ≤ (w 0).im) (hnorm : ‖w 0‖ ≤ T)
    (hgap : ∀ j < J, ‖w (j + 1) - w j‖ * ((w (j + 1)).im⁻¹ * (w j).im⁻¹) ≤ s)
    (hϑ : 0 < ϑ) (hϑ1 : ϑ ≤ 1)
    (hMR : ∀ j ≤ J, ‖Mof B (w j) (phi A (mdet B A (w j)))‖ + ‖Rof A (mdet B A (w j))‖ ≤ ϑ⁻¹)
    (hcD : 0 < cD)
    (hD : ∀ j ≤ J, cD ≤ ‖1 - Sfac1 B A (w j) (mdet B A (w j)) (mdet B A (w j)) *
      Sfac2 A (mdet B A (w j)) (mdet B A (w j))‖)
    (hΔ : ∀ j ≤ J, ‖Resid B A (u (w j)) (w j)‖ ≤ δ j)
    (hδ : ∀ j ≤ J, δ j ≤ descEps τ₀ T ϑ cD)
    (hs : 2 * τ₀⁻¹ * s ≤ descLam τ₀ ϑ cD / 2) :
    ∀ j ≤ J, ‖u (w j) - mdet B A (w j)‖ ≤ 2 * δ j / cD := by
  have hy0 : (0 : ℝ) < (Fintype.card p : ℝ) / Fintype.card n := h0.trans_le hy1
  have hcn : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  obtain ⟨hL1, hL4, hLτ⟩ := descL_ge (τ₀ := τ₀) hϑ hϑ1
  have hLp : 0 < descL τ₀ ϑ := lt_of_lt_of_le one_pos hL1
  have hm := isStieltjesOf_mdet hB hA
  have hT0 : 0 ≤ T := (norm_nonneg _).trans hnorm
  have hA0 := topA_pos h0 hT0
  have hτi : 0 < τ₀⁻¹ := inv_pos.mpr h0
  have hbase : ‖u (w 0) - mdet B A (w 0)‖ ≤ descLam τ₀ ϑ cD := by
    have h1 := top_stab hB hA h0 hnA hnB hy1 hy2 hu htop hnorm (hΔ 0 (Nat.zero_le _))
      ((hδ 0 (Nat.zero_le _)).trans ((min_le_left _ _).trans (min_le_left _ _)))
    have e1 : δ 0 ≤ descLam τ₀ ϑ cD * topA τ₀ T / (2 * τ₀⁻¹) :=
      (hδ 0 (Nat.zero_le _)).trans ((min_le_left _ _).trans (min_le_right _ _))
    have hA0' := hA0.ne'
    have hτi' := hτi.ne'
    calc ‖u (w 0) - mdet B A (w 0)‖ ≤ 2 * τ₀⁻¹ / topA τ₀ T * δ 0 := h1
      _ ≤ 2 * τ₀⁻¹ / topA τ₀ T * (descLam τ₀ ϑ cD * topA τ₀ T / (2 * τ₀⁻¹)) :=
          mul_le_mul_of_nonneg_left e1 (by positivity)
      _ = descLam τ₀ ϑ cD := by field_simp
  refine stab_of_D hB hA w (fun j => u (w j)) (fun j => mdet B A (w j)) δ J hL1 hcD hwim
    (fun j hj => hu.im_pos hy0 (hwim j hj)) (fun j hj => hm.im_pos hy0 (hwim j hj))
    (fun j hj => (mdet_spec hB hA (hwim j hj)).2) hD hΔ ?_ (hnA.trans hLτ) ?_ hbase ?_ hs ?_ ?_
  · intro j hj hΛ
    obtain ⟨-, -, k3, -⟩ := perturbation_bounds hB hA (hwim j hj) h0 h01 hnA hϑ hϑ1 (hMR j hj)
      (hΛ.trans (min_le_left _ _))
    have g1 := norm_nonneg (Mof B (w j) (phi A (u (w j))))
    have g2 := norm_nonneg (Rof A (u (w j)))
    have g3 := norm_nonneg (Mof B (w j) (phi A (mdet B A (w j))))
    have g4 := norm_nonneg (Rof A (mdet B A (w j)))
    have h5 : ϑ⁻¹ ≤ 4 / ϑ := by rw [div_eq_mul_inv]; linarith [inv_pos.mpr hϑ]
    have h6 := hMR j hj
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · exact ((div_le_iff₀ hcn).mp hy2).trans (mul_le_mul_of_nonneg_right hLτ hcn.le)
  · intro j hj
    have a1 := hwim (j + 1) hj
    have a2 := hwim j hj.le
    have k1 := hu.lip_vert hy0.le (hre j hj) a1 (hdown j hj)
    have k2 := mdet_lip (B := B) (A := A) hB hA a1 a2
    have k3 := hgap j hj
    have k4 : (Fintype.card p : ℝ) / Fintype.card n *
        (‖w (j + 1) - w j‖ * ((w (j + 1)).im⁻¹ * (w j).im⁻¹)) ≤ τ₀⁻¹ * s :=
      mul_le_mul hy2 k3 (by positivity) hτi.le
    have e : u (w (j + 1)) - mdet B A (w (j + 1)) = (u (w j) - mdet B A (w j)) +
        (u (w (j + 1)) - u (w j)) - (mdet B A (w (j + 1)) - mdet B A (w j)) := by ring
    have t1 := norm_sub_le ((u (w j) - mdet B A (w j)) + (u (w (j + 1)) - u (w j)))
      (mdet B A (w (j + 1)) - mdet B A (w j))
    have t2 := norm_add_le (u (w j) - mdet B A (w j)) (u (w (j + 1)) - u (w j))
    change ‖u (w (j + 1)) - mdet B A (w (j + 1))‖ ≤ ‖u (w j) - mdet B A (w j)‖ + 2 * τ₀⁻¹ * s
    rw [e]
    linarith
  · intro j hj
    have h1 : δ j ≤ cD * descLam τ₀ ϑ cD / 4 := (hδ j hj).trans (min_le_right _ _)
    rw [div_le_iff₀ hcD]
    linarith
  · calc 2 * descL τ₀ ϑ ^ 12 * descLam τ₀ ϑ cD
        ≤ 2 * descL τ₀ ϑ ^ 12 * (cD / (4 * descL τ₀ ϑ ^ 12)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = cD / 2 := by field_simp; ring

/-- Uniform resolvent norm and determinant lower bounds give stability with g = 1
and constant `max(1, 4/cD)` on a vertical domain under the explicit size bounds. -/
theorem gStableAt_of_D {τ ϑ cD : ℝ} (hB : Bᵀ = B) (hA : Aᵀ = A) (h0 : 0 < τ₀) (h01 : τ₀ ≤ 1)
    (hnA : ‖cx A‖ ≤ τ₀⁻¹) (hnB : ‖cx B‖ ≤ τ₀⁻¹)
    (hy1 : τ₀ ≤ (Fintype.card p : ℝ) / Fintype.card n)
    (hy2 : (Fintype.card p : ℝ) / Fintype.card n ≤ τ₀⁻¹) (hτ : 0 < τ)
    {S : ℕ → Set ℂ} {N : ℕ} (hN : 1 ≤ N) (hNtop : 1 + mesh N ≤ τ⁻¹) (D : SegDomAt τ S N)
    (hϑ : 0 < ϑ) (hϑ1 : ϑ ≤ 1) (hcD : 0 < cD)
    (hMR : ∀ w ∈ S N, ‖Mof B w (phi A (mdet B A w))‖ + ‖Rof A (mdet B A w)‖ ≤ ϑ⁻¹)
    (hD : ∀ w ∈ S N, cD ≤ ‖1 - Sfac1 B A w (mdet B A w) (mdet B A w) *
      Sfac2 A (mdet B A w) (mdet B A w)‖)
    (hlog : (Real.log N)⁻¹ ≤ min (descEps τ₀ (2 * τ⁻¹) ϑ cD) 1)
    (hN3 : 2 * τ₀⁻¹ * (N : ℝ) ^ (-3 : ℝ) ≤ descLam τ₀ ϑ cD / 2) :
    GStableAt B A τ S N (fun _ => 1) (max 1 (4 / cD)) := by
  intro u hu δ hδ z hz hres
  have hzim := D.im_pos hN hz
  have hy0 : (0 : ℝ) < (Fintype.card p : ℝ) / Fintype.card n := h0.trans_le hy1
  have hmem := fun j => segPt_mem D hN hz j
  have hΔ : ∀ j, ‖Resid B A (u (segPt τ N z j)) (segPt τ N z j)‖ ≤ δ (segPt τ N z j) :=
    fun j => (hres _ (segPt_mem_seg D hN hz j)).2.2
  have key := descent_core hB hA h0 h01 hnA hnB hy1 hy2 hu (segPt τ N z)
    (fun j => δ (segPt τ N z j)) (segJ τ N z)
    (fun j _ => D.im_pos hN (hmem j)) (fun j _ => rfl)
    (fun j hj => (segPt_step hN hτ.le hzim.le hj).1.le)
    (segPt_top hN hNtop hzim.le) (segPt_norm D hN hz 0)
    (fun j hj => segPt_gap D hN hτ.le hz hj) hϑ hϑ1
    (fun j _ => hMR _ (hmem j)) hcD (fun j _ => hD _ (hmem j)) (fun j _ => hΔ j)
    (fun j _ => (hδ.1 _ (hmem j)).2.trans (hlog.trans (min_le_left _ _))) hN3
    (segJ τ N z) le_rfl
  rw [segPt_last] at key
  have hδz := hδ.1 z hz
  have hδ0 : 0 ≤ δ z := (Real.rpow_nonneg (Nat.cast_nonneg N) _).trans hδz.1
  have hδ1 : δ z ≤ 1 := hδz.2.trans (hlog.trans (min_le_right _ _))
  have h1 := stab_one_of_descent hcD hδ0 hδ1 key
  change ‖u z - mdet B A z‖ ≤ max 1 (4 / cD) * δ z / (1 + √(δ z))
  refine h1.trans ?_
  have h2 : 0 ≤ 1 + √(δ z) := by positivity
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ0) h2

end Det

/-- The threshold `n₀`: for `τ ∈ (0, 1)`, `ε > 0`, `λ > 0` and any `c`, for all large `N`:
`N ≥ 1`, `1 + N⁻⁵ ≤ τ⁻¹`, `(log N)⁻¹ ≤ ε` and `c N⁻³ ≤ λ`. -/
theorem exists_n0_stab {τ ε lam : ℝ} (c : ℝ) (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε : 0 < ε)
    (hlam : 0 < lam) :
    ∃ n0 : ℕ, ∀ N : ℕ, n0 ≤ N →
      1 ≤ N ∧ 1 + mesh N ≤ τ⁻¹ ∧ (Real.log N)⁻¹ ≤ ε ∧ c * (N : ℝ) ^ (-3 : ℝ) ≤ lam := by
  obtain ⟨N0, hG, -, -⟩ := exists_gridOK hτ0 hτ1 0 hε
  have hlog : ∀ᶠ N : ℕ in atTop, (Real.log N)⁻¹ ≤ ε :=
    (tendsto_inv_atTop_zero.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually_le_const hε
  obtain ⟨n1, hn1⟩ := eventually_atTop.mp (hlog.and (gap_small c hlam))
  refine ⟨max N0 n1, fun N hN => ?_⟩
  have h1 : N0 ≤ N := (le_max_left _ _).trans hN
  have h2 := hn1 N ((le_max_right _ _).trans hN)
  exact ⟨hG.one_le h1, hG.top h1, h2.1, h2.2⟩

end AnisotropicLocalLaws
