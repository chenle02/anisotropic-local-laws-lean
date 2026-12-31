import AnisotropicLocalLaws.Edge.Inversion

/-! # Square-root behavior close to a regular edge

`edge_sqrt_size` bounds a square root and its imaginary part on both sides of an edge.
`EdgeData.im_mtC_bounds` compares the imaginary parts of the scalar trace and parameter.
`EdgeData.step4` bounds inverse norms and scalar quantities near the edge.
-/


open Metric Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators Topology ComplexConjugate

namespace AnisotropicLocalLaws

/-- `c₁ = (2/3)√(1/(2K))`. -/
noncomputable def edgeLow (τ₀ τ : ℝ) : ℝ := 2 / 3 * √(1 / (2 * edgeKc τ₀ τ))

/-- `C₁ = 2√(2/τ)`. -/
noncomputable def edgeUp (τ : ℝ) : ℝ := 2 * √(2 / τ)

/-- `c_α = τ₀/(τ₀⁻¹ + 4τ₀⁻² + 1)²`. -/
noncomputable def edgeAlo (τ₀ : ℝ) : ℝ := τ₀ / (τ₀⁻¹ + 4 * τ₀⁻¹ ^ 2 + 1) ^ 2

/-- `C_α = 4τ₀⁻¹/τ²`. -/
noncomputable def edgeAup (τ₀ τ : ℝ) : ℝ := 4 * τ₀⁻¹ / τ ^ 2

theorem edgeLow_pos {τ₀ τ : ℝ} (h0 : 0 < τ₀) (h : 0 < τ) : 0 < edgeLow τ₀ τ := by
  have := edgeKc_pos h0 h
  unfold edgeLow; positivity

theorem edgeUp_pos {τ : ℝ} (h : 0 < τ) : 0 < edgeUp τ := by unfold edgeUp; positivity

theorem edgeAlo_pos {τ₀ : ℝ} (h0 : 0 < τ₀) : 0 < edgeAlo τ₀ := by unfold edgeAlo; positivity

theorem edgeAup_pos {τ₀ τ : ℝ} (h0 : 0 < τ₀) (h : 0 < τ) : 0 < edgeAup τ₀ τ := by
  unfold edgeAup; positivity

theorem le_of_sq_le_sq {x y : ℝ} (h : x ^ 2 ≤ y ^ 2) (hy : 0 ≤ y) : x ≤ y :=
  (abs_le_of_sq_le_sq' h hy).2

/-- Two-sided bounds for the norm of an upper half-plane square root of `2*(w - e)/a`.
Its imaginary part has square-root size on one side and height divided by
square-root size on the other side. -/
theorem edge_sqrt_size {a e τ K : ℝ} {w s : ℂ} (hτ : 0 < τ) (ha : τ ≤ |a|) (haK : |a| ≤ K)
    (hw : 0 < w.im) (hs : s ^ 2 = 2 * (w - e) / (a : ℝ)) (hsi : 0 < s.im) :
    √(1 / (2 * K)) * √(|w.re - e| + w.im) ≤ ‖s‖ ∧ ‖s‖ ≤ √(2 / τ) * √(|w.re - e| + w.im) ∧
      (a * (w.re - e) ≤ 0 → √(1 / (2 * K)) * √(|w.re - e| + w.im) ≤ s.im ∧
        s.im ≤ √(2 / τ) * √(|w.re - e| + w.im)) ∧
      (0 ≤ a * (w.re - e) → √(1 / (2 * K)) * (w.im / √(|w.re - e| + w.im)) ≤ s.im ∧
        s.im ≤ √(2 / τ) * (w.im / √(|w.re - e| + w.im))) := by
  have ha0 : 0 < |a| := hτ.trans_le ha
  have hK : 0 < K := ha0.trans_le haK
  have hane : a ≠ 0 := abs_pos.mp ha0
  set κ := |w.re - e| with hκ
  set η := w.im with hη
  set D := ‖w - e‖ with hD
  have hκ0 : 0 ≤ κ := abs_nonneg _
  have hD2 : D ^ 2 = κ ^ 2 + η ^ 2 := by
    rw [hD, Complex.sq_norm, Complex.normSq_apply, hκ, sq_abs]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
    ring
  have hD0 : 0 ≤ D := norm_nonneg _
  have hDη : η ≤ D := by nlinarith
  have hDκ : κ ≤ D := by nlinarith
  have hDs : D ≤ κ + η := by nlinarith
  have n1 : ‖s‖ ^ 2 = 2 * D / |a| := by
    have h1 := congrArg norm hs
    rwa [norm_pow, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs] at h1
  have n2 : s.re ^ 2 - s.im ^ 2 = 2 * (w.re - e) / a := by
    have h1 := congrArg Complex.re hs
    rw [Complex.div_ofReal_re, pow_two, Complex.mul_re] at h1
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.sub_re,
      Complex.ofReal_re, zero_mul, sub_zero] at h1
    rw [← h1]; ring
  have n3 : ‖s‖ ^ 2 = s.re ^ 2 + s.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have n4 : s.im ^ 2 = D / |a| - (w.re - e) / a := by
    have e1 : 2 * D / |a| = 2 * (D / |a|) := by ring
    have e2 : 2 * (w.re - e) / a = 2 * ((w.re - e) / a) := by ring
    rw [n3, e1] at n1; rw [e2] at n2; linarith
  have q0 : 0 < κ + η := by linarith
  have q1 : √(κ + η) ^ 2 = κ + η := Real.sq_sqrt q0.le
  have c1 : √(1 / (2 * K)) ^ 2 = 1 / (2 * K) := Real.sq_sqrt (by positivity)
  have c2 : √(2 / τ) ^ 2 = 2 / τ := Real.sq_sqrt (by positivity)
  have i1 : 1 / K ≤ 1 / |a| := one_div_le_one_div_of_le ha0 haK
  have i2 : 1 / |a| ≤ 1 / τ := one_div_le_one_div_of_le hτ ha
  have i4 : 0 < 1 / |a| := by positivity
  have lo : ∀ {x y : ℝ}, 0 ≤ y → x ^ 2 ≤ y ^ 2 → x ≤ y := fun hy h => le_of_sq_le_sq h hy
  refine ⟨lo (norm_nonneg _) ?_, lo (by positivity) ?_, fun hside => ⟨lo hsi.le ?_,
    lo (by positivity) ?_⟩, fun hside => ⟨lo hsi.le ?_, lo (by positivity) ?_⟩⟩
  · rw [mul_pow, c1, q1, n1]
    calc 1 / (2 * K) * (κ + η) = 1 / K * ((κ + η) / 2) := by field_simp
      _ ≤ 1 / |a| * (2 * D) := mul_le_mul i1 (by linarith) (by positivity) i4.le
      _ = _ := by ring
  · rw [mul_pow, c2, q1, n1]
    calc 2 * D / |a| = 1 / |a| * (2 * D) := by ring
      _ ≤ 1 / τ * (2 * (κ + η)) := mul_le_mul i2 (by linarith) (by positivity) (by positivity)
      _ = _ := by ring
  · have e1 : (w.re - e) / a = -(κ / |a|) := by
      have h1 : (w.re - e) / a ≤ 0 := by
        have : (w.re - e) / a = a * (w.re - e) / a ^ 2 := by field_simp
        rw [this]; exact div_nonpos_of_nonpos_of_nonneg hside (sq_nonneg a)
      rw [hκ, ← abs_div, abs_of_nonpos h1, neg_neg]
    rw [mul_pow, c1, q1, n4, e1]
    calc 1 / (2 * K) * (κ + η) = 1 / K * ((κ + η) / 2) := by field_simp
      _ ≤ 1 / |a| * (D + κ) := mul_le_mul i1 (by linarith) (by positivity) i4.le
      _ = _ := by ring
  · have e1 : (w.re - e) / a = -(κ / |a|) := by
      have h1 : (w.re - e) / a ≤ 0 := by
        have : (w.re - e) / a = a * (w.re - e) / a ^ 2 := by field_simp
        rw [this]; exact div_nonpos_of_nonpos_of_nonneg hside (sq_nonneg a)
      rw [hκ, ← abs_div, abs_of_nonpos h1, neg_neg]
    rw [mul_pow, c2, q1, n4, e1]
    calc D / |a| - -(κ / |a|) = 1 / |a| * (D + κ) := by ring
      _ ≤ 1 / τ * (2 * (κ + η)) := mul_le_mul i2 (by linarith) (by positivity) (by positivity)
      _ = _ := by ring
  all_goals
    have e1 : (w.re - e) / a = κ / |a| := by
      have h1 : 0 ≤ (w.re - e) / a := by
        have : (w.re - e) / a = a * (w.re - e) / a ^ 2 := by field_simp
        rw [this]; exact div_nonneg hside (sq_nonneg a)
      rw [hκ, ← abs_div, abs_of_nonneg h1]
    have hDκ' : 0 < D + κ := by linarith
    have e2 : s.im ^ 2 = 1 / |a| * (η ^ 2 / (D + κ)) := by
      rw [n4, e1]; field_simp; linear_combination hD2
  · rw [mul_pow, div_pow, c1, q1, e2]
    calc 1 / (2 * K) * (η ^ 2 / (κ + η)) = 1 / K * (η ^ 2 / (2 * (κ + η))) := by field_simp
      _ ≤ 1 / |a| * (η ^ 2 / (D + κ)) := by
        refine mul_le_mul i1 ?_ (by positivity) i4.le
        exact div_le_div_of_nonneg_left (by positivity) hDκ' (by linarith)
  · rw [mul_pow, div_pow, c2, q1, e2]
    calc 1 / |a| * (η ^ 2 / (D + κ)) ≤ 1 / τ * (η ^ 2 / (κ + η)) := by
          refine mul_le_mul i2 ?_ (by positivity) (by positivity)
          exact div_le_div_of_nonneg_left (by positivity) q0 (by linarith)
      _ ≤ 2 / τ * (η ^ 2 / (κ + η)) := by gcongr; norm_num

section Matrix
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ} {τ₀ τ e he : ℝ}

/-- `Im m̃(h) ≍ Im h` on `𝔻₁`, with the constants `c_α`, `C_α`. -/
theorem EdgeData.im_mtC_bounds (H : EdgeData B A τ₀ τ e he) {h : ℂ}
    (hh : h ∈ ball (he : ℂ) (edgeR1 τ₀ τ)) (hi : 0 < h.im) :
    edgeAlo τ₀ * h.im ≤ (mtC n B h).im ∧ (mtC n B h).im ≤ edgeAup τ₀ τ * h.im := by
  obtain ⟨hp, hn⟩ := H.nonempty
  have hτ := H.tau_pos
  have hτ0 := H.tau0_pos
  have hB : (cx B).IsHermitian := real_symmetric_matrix_hermitian B H.symm_B
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hr : ‖h - he‖ ≤ τ / 2 := (mem_ball_iff_norm.1 hh).le.trans (min_le_left _ _)
  have g1 : ∀ j, τ / 2 ≤ ‖(hB.eigenvalues j : ℂ) - h‖ := fun j => by
    have h1 := norm_sub_norm_le ((hB.eigenvalues j : ℂ) - (he : ℂ)) (h - he)
    have h2 := H.regular.gap hB j
    rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub] at h2
    rw [sub_sub_sub_cancel_right] at h1
    linarith
  have g2 : ∀ j, ‖(hB.eigenvalues j : ℂ) - h‖ ≤ τ₀⁻¹ + 4 * τ₀⁻¹ ^ 2 + 1 := fun j => by
    have h1 := norm_sub_le (hB.eigenvalues j : ℂ) h
    have h2 := HermitianEigenvalueBound.herm_eig_le_norm _ hB j
    rw [norm_cx] at h2
    have h3 := norm_le_norm_add_norm_sub' h (he : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at h1 h3
    linarith [H.step1.1, H.norm_B, H.tau_le]
  rw [im_mtC hB hi]
  constructor
  · refine mul_le_mul_of_nonneg_right ?_ hi.le
    have h1 : ∑ _j : p, 1 / (τ₀⁻¹ + 4 * τ₀⁻¹ ^ 2 + 1) ^ 2 ≤
        ∑ j, 1 / ‖(hB.eigenvalues j : ℂ) - h‖ ^ 2 := Finset.sum_le_sum fun j _ => by
      have h2 : 0 < ‖(hB.eigenvalues j : ℂ) - h‖ := lt_of_lt_of_le (by positivity) (g1 j)
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ h2.le (g2 j) 2)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    calc edgeAlo τ₀ = τ₀ * (1 / (τ₀⁻¹ + 4 * τ₀⁻¹ ^ 2 + 1) ^ 2) := by rw [edgeAlo]; ring
      _ ≤ (Fintype.card p : ℝ) / Fintype.card n * (1 / (τ₀⁻¹ + 4 * τ₀⁻¹ ^ 2 + 1) ^ 2) :=
        mul_le_mul_of_nonneg_right H.aspect_low (by positivity)
      _ = (Fintype.card n : ℝ)⁻¹ *
          ((Fintype.card p : ℝ) * (1 / (τ₀⁻¹ + 4 * τ₀⁻¹ ^ 2 + 1) ^ 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  · refine mul_le_mul_of_nonneg_right ?_ hi.le
    refine (DysonExistence.alphaT_le (v := hB.eigenvalues) hN (half_pos hτ) g1).trans ?_
    calc _ ≤ τ₀⁻¹ / (τ / 2) ^ 2 := by gcongr; exact H.aspect_up
      _ = edgeAup τ₀ τ := by rw [edgeAup]; field_simp; norm_num

/-- Close to the edge, the inverse norms stay bounded, the parameter displacement has
square-root size, and its imaginary part is comparable to the scalar trace imaginary part. -/
theorem EdgeData.step4 (H : EdgeData B A τ₀ τ e he) {z : ℂ} (hz : 0 < z.im)
    (hze : ‖z - e‖ < 2 * edgeTau τ₀ τ) :
    ‖Mof B z (phi A (mdet B A z))‖ ≤ 2 / τ ∧ ‖Rof A (mdet B A z)‖ ≤ 2 * edgeL τ₀ τ ∧
      (edgeLow τ₀ τ * √(|z.re - e| + z.im) ≤ ‖z - phi A (mdet B A z) - he‖ ∧
        ‖z - phi A (mdet B A z) - he‖ ≤ edgeUp τ * √(|z.re - e| + z.im)) ∧
      (deriv (deriv (xtilde B A)) he * (z.re - e) ≤ 0 →
        edgeLow τ₀ τ * √(|z.re - e| + z.im) ≤ (z - phi A (mdet B A z)).im ∧
          (z - phi A (mdet B A z)).im ≤ edgeUp τ * √(|z.re - e| + z.im)) ∧
      (0 ≤ deriv (deriv (xtilde B A)) he * (z.re - e) →
        edgeLow τ₀ τ * (z.im / √(|z.re - e| + z.im)) ≤ (z - phi A (mdet B A z)).im ∧
          (z - phi A (mdet B A z)).im ≤ edgeUp τ * (z.im / √(|z.re - e| + z.im))) ∧
      edgeAlo τ₀ * (z - phi A (mdet B A z)).im ≤ (mdet B A z).im ∧
      (mdet B A z).im ≤ edgeAup τ₀ τ * (z - phi A (mdet B A z)).im := by
  obtain ⟨ψ, h0, h1, h2, h3⟩ := H.chart
  have hane : deriv (deriv (xtilde B A)) he ≠ 0 := by
    intro h; have := H.regular.curv; rw [h, abs_zero] at this; linarith [H.tau_pos]
  obtain ⟨s, hs, hsi⟩ := exists_sqrt_im_pos
    (ζ := 2 * (z - e) / (deriv (deriv (xtilde B A)) he : ℝ)) (by
      rw [Complex.div_ofReal_im]
      have : (2 * (z - (e : ℂ))).im = 2 * z.im := by simp
      rw [this]
      exact div_ne_zero (by positivity) hane)
  obtain ⟨hb, hm, -, b1, b2, b3, b4⟩ := H.step3 h0 h1 h2 h3 hz hze hs hsi
  obtain ⟨c1, c2, c3, c4⟩ := edge_sqrt_size H.tau_pos H.regular.curv H.curv_le hz hs hsi
  have hb1 := ball_subset_ball (edgeRc_lt H.tau0_pos H.tau_pos).le hb
  obtain ⟨-, k1, k2, -, -⟩ := H.step2 hb1
  obtain ⟨a1, a2⟩ := H.im_mtC_bounds hb1 (lt_of_lt_of_le (by linarith) b3)
  rw [← hm] at k2 a1 a2
  unfold edgeLow edgeUp
  refine ⟨by rw [Mof_eq_sub]; exact k1, k2, ⟨by linarith, by linarith⟩, fun hside => ?_,
    fun hside => ?_, a1, a2⟩
  · obtain ⟨d1, d2⟩ := c3 hside
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨d1, d2⟩ := c4 hside
    exact ⟨by linarith, by linarith⟩

end Matrix

end AnisotropicLocalLaws
