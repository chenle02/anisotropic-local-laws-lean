import AnisotropicLocalLaws.Dyson.Perturbation
import AnisotropicLocalLaws.Edge.NearEdge

/-! # Quadratic stability in edge coordinates

`IsEdgeChart` describes a quadratic coordinate respecting conjugation near a regular edge.
`EdgeData.Q_size` bounds the coordinate of the deterministic parameter.
`EdgeData.edge_quadratic` controls coordinate errors using the scalar equation residual.
-/


open Metric Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators Topology ComplexConjugate

namespace AnisotropicLocalLaws

/-- `ϑ = (2/τ + 2L)⁻¹`, so that `‖M‖ + ‖R‖ ≤ ϑ⁻¹` near the edge. -/
noncomputable def edgeTh (τ₀ τ : ℝ) : ℝ := (2 / τ + 2 * edgeL τ₀ τ)⁻¹

/-- `λ₂ = τ₀²ϑ³r_*/8`. -/
noncomputable def edgeLam (τ₀ τ : ℝ) : ℝ := τ₀ ^ 2 * edgeTh τ₀ τ ^ 3 * edgeRc τ₀ τ / 8

/-- `Γ = 16L²τ₀⁻²τ⁻¹`. -/
noncomputable def edgeGam (τ₀ τ : ℝ) : ℝ := 16 * edgeL τ₀ τ ^ 2 * τ₀⁻¹ ^ 2 * τ⁻¹

theorem edgeTh_pos {τ₀ τ : ℝ} (h0 : 0 < τ₀) (h : 0 < τ) : 0 < edgeTh τ₀ τ := by
  have := edgeL_pos h0 h
  unfold edgeTh; positivity

theorem edgeLam_pos {τ₀ τ : ℝ} (h0 : 0 < τ₀) (h : 0 < τ) : 0 < edgeLam τ₀ τ := by
  have h1 := edgeTh_pos h0 h
  have h2 := edgeRc_pos h0 h
  unfold edgeLam; positivity

/-- A coordinate centered at the edge parameter that makes the edge map quadratic,
respects conjugation, and differs from translation by a map with Lipschitz constant `1/2`. -/
structure IsEdgeChart {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
    (B : Matrix p p ℝ) (A : Matrix n n ℝ) (τ₀ τ e he : ℝ) (ψ : ℂ → ℂ) : Prop where
  zero : ψ he = 0
  sq : ∀ h ∈ ball (he : ℂ) (edgeRc τ₀ τ),
    zt B A h = e + (deriv (deriv (xtilde B A)) he : ℝ) / 2 * ψ h ^ 2
  symm : ∀ h ∈ ball (he : ℂ) (edgeRc τ₀ τ), ψ (conj h) = conj (ψ h)
  lip : ∀ h ∈ ball (he : ℂ) (edgeRc τ₀ τ), ∀ h' ∈ ball (he : ℂ) (edgeRc τ₀ τ),
    ‖ψ h - ψ h' - (h - h')‖ ≤ 1 / 2 * ‖h - h'‖

section Matrix
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ} {τ₀ τ e he : ℝ} {ψ : ℂ → ℂ}

theorem EdgeData.exists_chart (H : EdgeData B A τ₀ τ e he) :
    ∃ ψ : ℂ → ℂ, IsEdgeChart B A τ₀ τ e he ψ := by
  obtain ⟨ψ, h0, h1, h2, h3⟩ := H.chart
  exact ⟨ψ, h0, h1, h2, h3⟩

/-- `Q = ψ(h(w))` is the square root `s_w` in the upper half plane, `|Q| ≍ √(κ + Im w)` and
`|h(w) - hₑ| ≤ 2|Q|`, for `|w - e| < 2τ_*`. -/
theorem EdgeData.Q_size (H : EdgeData B A τ₀ τ e he) (hψ : IsEdgeChart B A τ₀ τ e he ψ) {w : ℂ}
    (hw : 0 < w.im) (hwe : ‖w - e‖ < 2 * edgeTau τ₀ τ) :
    ψ (w - phi A (mdet B A w)) ^ 2 = 2 * (w - e) / (deriv (deriv (xtilde B A)) he : ℝ) ∧
      0 < (ψ (w - phi A (mdet B A w))).im ∧
      √(1 / (2 * edgeKc τ₀ τ)) * √(|w.re - e| + w.im) ≤ ‖ψ (w - phi A (mdet B A w))‖ ∧
      ‖ψ (w - phi A (mdet B A w))‖ ≤ √(2 / τ) * √(|w.re - e| + w.im) ∧
      w - phi A (mdet B A w) ∈ ball (he : ℂ) (edgeRc τ₀ τ) ∧
      mdet B A w = mtC n B (w - phi A (mdet B A w)) ∧
      ‖w - phi A (mdet B A w) - he‖ ≤ 2 * ‖ψ (w - phi A (mdet B A w))‖ := by
  have hane : deriv (deriv (xtilde B A)) he ≠ 0 := by
    intro h; have := H.regular.curv; rw [h, abs_zero] at this; linarith [H.tau_pos]
  obtain ⟨s, hs, hsi⟩ := exists_sqrt_im_pos
    (ζ := 2 * (w - e) / (deriv (deriv (xtilde B A)) he : ℝ)) (by
      rw [Complex.div_ofReal_im]
      have : (2 * (w - (e : ℂ))).im = 2 * w.im := by simp
      rw [this]
      exact div_ne_zero (by positivity) hane)
  obtain ⟨hb, hm, h1, -, b2, -, -⟩ := H.step3 hψ.zero hψ.sq hψ.symm hψ.lip hw hwe hs hsi
  obtain ⟨c1, c2, -, -⟩ := edge_sqrt_size H.tau_pos H.regular.curv H.curv_le hw hs hsi
  rw [h1]
  exact ⟨hs, hsi, c1, c2, hb, hm, b2⟩

/-- On the edge neighborhood, the scalar trace map has Lipschitz constant `4*τ₀⁻¹/τ^2`. -/
theorem EdgeData.mtC_sub_le (H : EdgeData B A τ₀ τ e he) {h k : ℂ}
    (hh : h ∈ ball (he : ℂ) (edgeR1 τ₀ τ)) (hk : k ∈ ball (he : ℂ) (edgeR1 τ₀ τ)) :
    ‖mtC n B k - mtC n B h‖ ≤ 4 * τ₀⁻¹ / τ ^ 2 * ‖k - h‖ := by
  obtain ⟨hp, hn⟩ := H.nonempty
  have hτ := H.tau_pos
  have hB : (cx B).IsHermitian := real_symmetric_matrix_hermitian B H.symm_B
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have gap : ∀ x ∈ ball (he : ℂ) (edgeR1 τ₀ τ), ∀ j, τ / 2 ≤ ‖(hB.eigenvalues j : ℂ) - x‖ := by
    intro x hx j
    have h0 : ‖x - he‖ ≤ τ / 2 := (mem_ball_iff_norm.1 hx).le.trans (min_le_left _ _)
    have h1 := norm_sub_norm_le ((hB.eigenvalues j : ℂ) - (he : ℂ)) (x - he)
    have h2 := H.regular.gap hB j
    rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub] at h2
    rw [sub_sub_sub_cancel_right] at h1
    linarith
  have ne : ∀ x ∈ ball (he : ℂ) (edgeR1 τ₀ τ), ∀ j, (hB.eigenvalues j : ℂ) - x ≠ 0 :=
    fun x hx j => norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (gap x hx j))
  rw [mtC_eq_pC hB (ne k hk), mtC_eq_pC hB (ne h hh), EdgeBranch.pC, EdgeBranch.pC,
    ← mul_sub, ← Finset.sum_sub_distrib]
  refine (norm_average_le hN _ (C := 4 / τ ^ 2 * ‖k - h‖) fun j => ?_).trans ?_
  · have e1 : ((hB.eigenvalues j : ℂ) - k)⁻¹ - ((hB.eigenvalues j : ℂ) - h)⁻¹ =
        (((hB.eigenvalues j : ℂ) - k) * ((hB.eigenvalues j : ℂ) - h))⁻¹ * (k - h) := by
      have h1 := ne k hk j
      have h2 := ne h hh j
      field_simp
      ring
    rw [e1, norm_mul, norm_inv, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine (inv_anti₀ (by positivity) (mul_le_mul (gap k hk j) (gap h hh j) (by positivity)
      (norm_nonneg _))).trans (le_of_eq (by field_simp; norm_num))
  · calc _ ≤ τ₀⁻¹ * (4 / τ ^ 2 * ‖k - h‖) :=
          mul_le_mul_of_nonneg_right H.aspect_up (by positivity)
      _ = _ := by ring

/-- A small scalar residual controls the product of the coordinate sum and difference,
while the parameter and coordinate errors control each other. -/
theorem EdgeData.edge_quadratic (H : EdgeData B A τ₀ τ e he)
    (hψ : IsEdgeChart B A τ₀ τ e he ψ) {w v : ℂ} {δ : ℝ} (hw : 0 < w.im)
    (hwe : ‖w - e‖ < edgeTau τ₀ τ / 8) (hv : 0 < v.im)
    (hvm : ‖v - mdet B A w‖ ≤ edgeLam τ₀ τ) (hδ : ‖Resid B A v w‖ ≤ δ)
    (hδ1 : δ ≤ τ₀ / (4 * edgeL τ₀ τ)) :
    ‖ψ (w - phi A v) - ψ (w - phi A (mdet B A w))‖ *
        ‖ψ (w - phi A v) + ψ (w - phi A (mdet B A w))‖ ≤ edgeGam τ₀ τ * δ ∧
      ‖v - mdet B A w‖ ≤ 8 * τ₀⁻¹ / τ ^ 2 *
        ‖ψ (w - phi A v) - ψ (w - phi A (mdet B A w))‖ + δ ∧
      ‖ψ (w - phi A v) - ψ (w - phi A (mdet B A w))‖ ≤
        3 / (τ₀ ^ 2 * edgeTh τ₀ τ ^ 2) * ‖v - mdet B A w‖ := by
  obtain ⟨hp0, hn0⟩ := H.nonempty
  have hτ := H.tau_pos
  have hτ0 := H.tau0_pos
  have hL := edgeL_pos hτ0 hτ
  have hT := edgeTau_pos hτ0 hτ
  have hr := edgeRc_pos hτ0 hτ
  have hr1 := edgeRc_lt hτ0 hτ
  have hr2 : edgeR1 τ₀ τ ≤ τ / 2 := min_le_left _ _
  have hnA : ‖cx A‖ ≤ τ₀⁻¹ := by rw [norm_cx]; exact H.norm_A
  have hϑ : 0 < edgeTh τ₀ τ := by unfold edgeTh; positivity
  have hϑ1 : edgeTh τ₀ τ ≤ 1 := by
    refine inv_le_one_of_one_le₀ ?_
    have : 1 ≤ 2 / τ := by rw [le_div_iff₀ hτ]; linarith [H.tau_le]
    linarith
  have hwe2 : ‖w - e‖ < 2 * edgeTau τ₀ τ := by linarith
  obtain ⟨q1, -, -, -, q5, q6, q7⟩ := H.Q_size hψ hw hwe2
  obtain ⟨m1, m2, -⟩ := H.step4 hw hwe2
  set m := mdet B A w with hm
  set h := w - phi A m with hh
  set k := w - phi A v with hk
  set a := deriv (deriv (xtilde B A)) he with ha
  have ha1 : τ ≤ |a| := H.regular.curv
  have ha0 : 0 < |a| := hτ.trans_le ha1
  -- `|h - hₑ| < r_*/4`
  have hQ : ‖ψ h‖ < edgeRc τ₀ τ / 8 := by
    have h1 := congrArg norm q1
    rw [norm_pow, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs] at h1
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [h1, div_lt_iff₀ ha0]
    unfold edgeTau at hwe
    nlinarith [mul_le_mul_of_nonneg_left ha1 (sq_nonneg (edgeRc τ₀ τ / 8))]
  -- `|k - h| ≤ r_*/4`
  have hMR : ‖Mof B w (phi A m)‖ + ‖Rof A m‖ ≤ (edgeTh τ₀ τ)⁻¹ := by
    rw [edgeTh, inv_inv]; exact add_le_add m1 m2
  have hvm' : ‖v - m‖ ≤ τ₀ ^ 2 * edgeTh τ₀ τ ^ 3 / 4 := by
    refine hvm.trans ?_
    have h1 : edgeRc τ₀ τ ≤ 2 := by linarith [H.tau_le]
    have h2 : 0 < τ₀ ^ 2 * edgeTh τ₀ τ ^ 3 := by positivity
    unfold edgeLam
    nlinarith
  obtain ⟨-, -, -, hp⟩ := perturbation_bounds H.symm_B H.symm_A hw hτ0 H.tau0_le hnA hϑ hϑ1 hMR
    hvm'
  have hkh : ‖k - h‖ ≤ 2 / (τ₀ ^ 2 * edgeTh τ₀ τ ^ 2) * ‖v - m‖ := by
    rw [hk, hh, sub_sub_sub_cancel_left, norm_sub_rev]; exact hp
  have hkh4 : ‖k - h‖ ≤ edgeRc τ₀ τ / 4 := by
    calc ‖k - h‖ ≤ 2 / (τ₀ ^ 2 * edgeTh τ₀ τ ^ 2) * edgeLam τ₀ τ :=
          hkh.trans (mul_le_mul_of_nonneg_left hvm (by positivity))
      _ = edgeTh τ₀ τ * (edgeRc τ₀ τ / 4) := by rw [edgeLam]; field_simp; norm_num
      _ ≤ 1 * (edgeRc τ₀ τ / 4) := mul_le_mul_of_nonneg_right hϑ1 (by positivity)
      _ = _ := one_mul _
  have hkb : k ∈ ball (he : ℂ) (edgeRc τ₀ τ) := by
    rw [mem_ball_iff_norm]
    have h1 := norm_add_le (k - h) (h - he)
    rw [sub_add_sub_cancel] at h1
    linarith
  have hkb1 := ball_subset_ball hr1.le hkb
  have hhb1 := ball_subset_ball hr1.le q5
  -- `d` and `|k - h|`
  have hlip := hψ.lip k hkb h q5
  have d1 : ‖k - h‖ ≤ 2 * ‖ψ k - ψ h‖ := by
    have := norm_sub_norm_le (k - h) (ψ k - ψ h)
    rw [norm_sub_rev (k - h)] at this
    linarith
  have d2 : ‖ψ k - ψ h‖ ≤ 3 / 2 * ‖k - h‖ := by
    have := norm_sub_norm_le (ψ k - ψ h) (k - h)
    linarith
  -- `v = m̃(k) + Δ`
  have hres : v - mtC n B k = Resid B A v w := by
    rw [Resid, mtC, Mof_eq_sub B w]
  have hδv : ‖v - mtC n B k‖ ≤ δ := by rw [hres]; exact hδ
  have hki : 0 < k.im := im_sub_phi_pos H.symm_A hw hv
  have hmk : 0 < (mtC n B k).im := (mul_pos (edgeAlo_pos hτ0) hki).trans_le
    (H.im_mtC_bounds hkb1 hki).1
  obtain ⟨-, -, r2, -, -⟩ := H.step2 hkb1
  have hR := (R_perturbation (isUnit_one_add_smul H.symm_A hmk) r2 (by
    calc ‖v - mtC n B k‖ * (2 * (2 * edgeL τ₀ τ) * ‖cx A‖)
        ≤ τ₀ / (4 * edgeL τ₀ τ) * (2 * (2 * edgeL τ₀ τ) * τ₀⁻¹) := by
          refine mul_le_mul (hδv.trans hδ1) ?_ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hnA (by positivity)
      _ = 1 := by field_simp; norm_num)).2.2
  have hwz : ‖w - zt B A k‖ ≤ 8 * edgeL τ₀ τ ^ 2 * τ₀⁻¹ ^ 2 * δ := by
    have e1 : w - zt B A k = phi A v - phi A (mtC n B k) := by rw [zt, hk]; ring
    rw [e1]
    refine hR.trans ?_
    calc 2 * (2 * edgeL τ₀ τ) ^ 2 * ‖cx A‖ ^ 2 * ‖v - mtC n B k‖
        ≤ 2 * (2 * edgeL τ₀ τ) ^ 2 * τ₀⁻¹ ^ 2 * δ := by gcongr
      _ = _ := by ring
  refine ⟨?_, ?_, ?_⟩
  · -- `w - z(k) = (a/2)(Q² - P²)`
    have haC : (a : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]; exact abs_pos.mp ha0
    have e1 : (ψ k - ψ h) * (ψ k + ψ h) = -(2 / a * (w - zt B A k)) := by
      have e2 : (ψ k - ψ h) * (ψ k + ψ h) = ψ k ^ 2 - ψ h ^ 2 := by ring
      rw [e2, q1, hψ.sq k hkb]
      field_simp
      ring
    rw [← norm_mul, e1, norm_neg, norm_mul, norm_div, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs]
    calc 2 / |a| * ‖w - zt B A k‖ ≤ 2 / τ * (8 * edgeL τ₀ τ ^ 2 * τ₀⁻¹ ^ 2 * δ) := by gcongr
      _ = _ := by rw [edgeGam]; ring
  · have h1 := H.mtC_sub_le hhb1 hkb1
    rw [← q6] at h1
    have h2 := norm_add_le (v - mtC n B k) (mtC n B k - m)
    rw [sub_add_sub_cancel] at h2
    have h3 : 4 * τ₀⁻¹ / τ ^ 2 * ‖k - h‖ ≤ 4 * τ₀⁻¹ / τ ^ 2 * (2 * ‖ψ k - ψ h‖) :=
      mul_le_mul_of_nonneg_left d1 (by positivity)
    have h4 : 4 * τ₀⁻¹ / τ ^ 2 * (2 * ‖ψ k - ψ h‖) = 8 * τ₀⁻¹ / τ ^ 2 * ‖ψ k - ψ h‖ := by ring
    linarith
  · calc _ ≤ 3 / 2 * ‖k - h‖ := d2
      _ ≤ 3 / 2 * (2 / (τ₀ ^ 2 * edgeTh τ₀ τ ^ 2) * ‖v - m‖) :=
        mul_le_mul_of_nonneg_left hkh (by norm_num)
      _ = _ := by ring

end Matrix

end AnisotropicLocalLaws
