import AnisotropicLocalLaws.Edge.QuadraticEstimate

/-! # Variation of quadratic edge coordinates

`EdgeData.near_point` keeps a perturbed parameter inside the edge chart.
`EdgeData.P_move` bounds changes of the chart by changes of energy and scalar parameter.
`EdgeData.Q_mono` compares chart norms by distance to the edge.
-/


open Metric Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators Topology

namespace AnisotropicLocalLaws

/-- `C_φ = τ₀⁻²(4/ϑ)²`, the Lipschitz constant of `φ` near `m(w)`. -/
noncomputable def edgeCphi (τ₀ τ : ℝ) : ℝ := τ₀⁻¹ ^ 2 * (4 / edgeTh τ₀ τ) ^ 2

theorem edgeCphi_pos {τ₀ τ : ℝ} (h0 : 0 < τ₀) (h : 0 < τ) : 0 < edgeCphi τ₀ τ := by
  have := edgeTh_pos h0 h
  unfold edgeCphi; positivity

section Matrix
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ} {τ₀ τ e he : ℝ} {ψ : ℂ → ℂ}

/-- A common auxiliary inverse bound gives a Lipschitz bound for `phi`. -/
theorem edgeLaw_norm_phi_sub_le {u v : ℂ} {a L : ℝ} (hu : IsUnit (1 + u • cx A))
    (hv : IsUnit (1 + v • cx A)) (ha : ‖cx A‖ ≤ a) (hL : ‖Rof A u‖ ≤ L) (hL' : ‖Rof A v‖ ≤ L) :
    ‖phi A u - phi A v‖ ≤ a ^ 2 * L ^ 2 * ‖u - v‖ := by
  have ha0 : 0 ≤ a := (norm_nonneg _).trans ha
  have hL0 : 0 ≤ L := (norm_nonneg _).trans hL
  have hX : ‖cx A * Rof A u * cx A * Rof A v‖ ≤ a * L * a * L := by
    have k1 : ‖cx A * Rof A u‖ ≤ a * L :=
      (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul ha hL (norm_nonneg _) ha0)
    have k2 : ‖cx A * Rof A u * cx A‖ ≤ a * L * a :=
      (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul k1 ha (norm_nonneg _) (by positivity))
    exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul k2 hL' (norm_nonneg _) (by positivity))
  have hc : (Fintype.card n : ℝ)⁻¹ * (Fintype.card n : ℝ) ≤ 1 := inv_mul_le_one
  have hS : ‖Sfac2 A u v‖ ≤ a * L * a * L := by
    refine (norm_ninv_trace_le' _).trans ?_
    rw [← mul_assoc]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans hX
  rw [phi_sub hu hv, norm_mul, norm_sub_rev]
  calc ‖u - v‖ * ‖Sfac2 A u v‖ ≤ ‖u - v‖ * (a * L * a * L) :=
        mul_le_mul_of_nonneg_left hS (norm_nonneg _)
    _ = _ := by ring

/-- Close to the edge and the deterministic scalar solution, the perturbed parameter
lies in the chart ball and its auxiliary inverse has norm at most `4/edgeTh`. -/
theorem EdgeData.near_point (H : EdgeData B A τ₀ τ e he) (hψ : IsEdgeChart B A τ₀ τ e he ψ)
    {w v : ℂ} (hw : 0 < w.im) (hwe : ‖w - e‖ < edgeTau τ₀ τ / 8)
    (hvm : ‖v - mdet B A w‖ ≤ edgeLam τ₀ τ) :
    w - phi A v ∈ ball (he : ℂ) (edgeRc τ₀ τ) ∧ IsUnit (1 + v • cx A) ∧
      ‖Rof A v‖ ≤ 4 / edgeTh τ₀ τ := by
  obtain ⟨hp0, hn0⟩ := H.nonempty
  have hτ := H.tau_pos
  have hτ0 := H.tau0_pos
  have hT := edgeTau_pos hτ0 hτ
  have hr := edgeRc_pos hτ0 hτ
  have hr1 := edgeRc_lt hτ0 hτ
  have hr2 : edgeR1 τ₀ τ ≤ τ / 2 := min_le_left _ _
  have hL := edgeL_pos hτ0 hτ
  have hnA : ‖cx A‖ ≤ τ₀⁻¹ := by rw [norm_cx]; exact H.norm_A
  have hϑ := edgeTh_pos hτ0 hτ
  have hϑ1 : edgeTh τ₀ τ ≤ 1 := by
    refine inv_le_one_of_one_le₀ ?_
    have : 1 ≤ 2 / τ := by rw [le_div_iff₀ hτ]; linarith [H.tau_le]
    linarith
  have hwe2 : ‖w - e‖ < 2 * edgeTau τ₀ τ := by linarith
  obtain ⟨q1, -, -, -, -, -, q7⟩ := H.Q_size hψ hw hwe2
  obtain ⟨m1, m2, -⟩ := H.step4 hw hwe2
  set m := mdet B A w
  set a := deriv (deriv (xtilde B A)) he
  have ha1 : τ ≤ |a| := H.regular.curv
  have hQ : ‖ψ (w - phi A m)‖ < edgeRc τ₀ τ / 8 := by
    have h1 := congrArg norm q1
    rw [norm_pow, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs] at h1
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [h1, div_lt_iff₀ (hτ.trans_le ha1)]
    unfold edgeTau at hwe
    nlinarith [mul_le_mul_of_nonneg_left ha1 (sq_nonneg (edgeRc τ₀ τ / 8))]
  have hMR : ‖Mof B w (phi A m)‖ + ‖Rof A m‖ ≤ (edgeTh τ₀ τ)⁻¹ := by
    rw [edgeTh, inv_inv]; exact add_le_add m1 m2
  have hvm' : ‖v - m‖ ≤ τ₀ ^ 2 * edgeTh τ₀ τ ^ 3 / 4 := by
    refine hvm.trans ?_
    have h1 : edgeRc τ₀ τ ≤ 2 := by linarith [H.tau_le]
    have h2 : 0 < τ₀ ^ 2 * edgeTh τ₀ τ ^ 3 := by positivity
    unfold edgeLam
    nlinarith
  obtain ⟨u1, -, u3, u4⟩ := perturbation_bounds H.symm_B H.symm_A hw hτ0 H.tau0_le hnA hϑ hϑ1
    hMR hvm'
  refine ⟨?_, u1, by linarith [norm_nonneg (Mof B w (phi A v))]⟩
  have hkh4 : ‖phi A v - phi A m‖ ≤ edgeRc τ₀ τ / 4 := by
    calc _ ≤ 2 / (τ₀ ^ 2 * edgeTh τ₀ τ ^ 2) * edgeLam τ₀ τ :=
          u4.trans (mul_le_mul_of_nonneg_left hvm (by positivity))
      _ = edgeTh τ₀ τ * (edgeRc τ₀ τ / 4) := by rw [edgeLam]; field_simp; norm_num
      _ ≤ 1 * (edgeRc τ₀ τ / 4) := mul_le_mul_of_nonneg_right hϑ1 (by positivity)
      _ = _ := one_mul _
  rw [mem_ball_iff_norm]
  have e1 : w - phi A v - he = (w - phi A m - he) - (phi A v - phi A m) := by ring
  rw [e1]
  have := norm_sub_le (w - phi A m - he) (phi A v - phi A m)
  linarith

/-- **The move of `P`**: `|ψ(w' - φ(v')) - ψ(w - φ(v))| ≤ (3/2)(|w' - w| + C_φ|v' - v|)`. With
`v = m(w)`, `v' = m(w')` it is the move of `Q`. -/
theorem EdgeData.P_move (H : EdgeData B A τ₀ τ e he) (hψ : IsEdgeChart B A τ₀ τ e he ψ)
    {w v w' v' : ℂ} (hw : 0 < w.im) (hwe : ‖w - e‖ < edgeTau τ₀ τ / 8)
    (hvm : ‖v - mdet B A w‖ ≤ edgeLam τ₀ τ) (hw' : 0 < w'.im)
    (hwe' : ‖w' - e‖ < edgeTau τ₀ τ / 8) (hvm' : ‖v' - mdet B A w'‖ ≤ edgeLam τ₀ τ) :
    ‖ψ (w' - phi A v') - ψ (w - phi A v)‖ ≤
      3 / 2 * (‖w' - w‖ + edgeCphi τ₀ τ * ‖v' - v‖) := by
  obtain ⟨b1, b2, b3⟩ := H.near_point hψ hw hwe hvm
  obtain ⟨c1, c2, c3⟩ := H.near_point hψ hw' hwe' hvm'
  have hnA : ‖cx A‖ ≤ τ₀⁻¹ := by rw [norm_cx]; exact H.norm_A
  have h1 := hψ.lip _ c1 _ b1
  have h2 := edgeLaw_norm_phi_sub_le c2 b2 hnA c3 b3
  set k := w - phi A v with hk
  set k' := w' - phi A v' with hk'
  have h3 := norm_sub_norm_le (ψ k' - ψ k) (k' - k)
  have h4 : ‖k' - k‖ ≤ ‖w' - w‖ + ‖phi A v' - phi A v‖ := by
    have : k' - k = (w' - w) - (phi A v' - phi A v) := by rw [hk, hk']; ring
    rw [this]; exact norm_sub_le _ _
  unfold edgeCphi
  linarith

/-- **`|s_{w'}| ≤ |s_w|`** when `|w' - e| ≤ |w - e|`, since `|s_w|² = 2|w - e|/|x''(hₑ)|`. -/
theorem EdgeData.Q_mono (H : EdgeData B A τ₀ τ e he) (hψ : IsEdgeChart B A τ₀ τ e he ψ)
    {w w' : ℂ} (hw : 0 < w.im) (hwe : ‖w - e‖ < 2 * edgeTau τ₀ τ) (hw' : 0 < w'.im)
    (hle : ‖w' - e‖ ≤ ‖w - e‖) :
    ‖ψ (w' - phi A (mdet B A w'))‖ ≤ ‖ψ (w - phi A (mdet B A w))‖ := by
  have h1 := congrArg norm (H.Q_size hψ hw hwe).1
  have h2 := congrArg norm (H.Q_size hψ hw' (hle.trans_lt hwe)).1
  rw [norm_pow, norm_div, norm_mul] at h1 h2
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [h1, h2]
  gcongr

end Matrix

end AnisotropicLocalLaws
