import AnisotropicLocalLaws.BoundedSupport.LargeHeight

/-! # Resolvent bounds from a positive imaginary part of h

`norm_h_le` bounds h by the spectral parameter under norm and aspect ratio bounds.
`im_mdet_ge` bounds the imaginary part of m from below using h.
`Imh_criterion` gives bounds for the two deterministic resolvents and a positive
lower bound for Im m when Im h is bounded below and the spectral parameter is bounded.
-/

open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

/-- The bound `H = 8 τ₀⁻² (1 + 2τ⁻¹)` for `|h(z)|` on `|z| ≤ 2τ⁻¹`. -/
noncomputable def imhH (τ τ0 : ℝ) : ℝ := 8 * τ0⁻¹ ^ 2 * (1 + 2 * τ⁻¹)

/-- The lower bound `c = ω τ₀ / (τ₀⁻¹ + H)²` for the imaginary part of m. -/
noncomputable def imhLow (ω τ τ0 : ℝ) : ℝ := ω * τ0 / (τ0⁻¹ + imhH τ τ0) ^ 2

/-- The resolvent bound `C = ω⁻¹ + 2 / (ω τ₀ c)`. -/
noncomputable def imhUp (ω τ τ0 : ℝ) : ℝ := ω⁻¹ + 2 / (ω * τ0 * imhLow ω τ τ0)

theorem imhH_pos {τ τ0 : ℝ} (hτ : 0 < τ) (hτ0 : 0 < τ0) : 0 < imhH τ τ0 := by
  unfold imhH; positivity

theorem imhLow_pos {ω τ τ0 : ℝ} (hω : 0 < ω) (hτ : 0 < τ) (hτ0 : 0 < τ0) :
    0 < imhLow ω τ τ0 := by
  have := imhH_pos hτ hτ0
  unfold imhLow; positivity

theorem imhLow_le_one {ω τ τ0 : ℝ} (hω : 0 < ω) (hω1 : ω ≤ 1) (hτ : 0 < τ) (hτ0 : 0 < τ0)
    (hτ1 : τ0 ≤ 1) : imhLow ω τ τ0 ≤ 1 := by
  have h1 := imhH_pos hτ hτ0
  have h2 : 1 ≤ τ0⁻¹ := (one_le_inv₀ hτ0).mpr hτ1
  have h3 : 1 ≤ (τ0⁻¹ + imhH τ τ0) ^ 2 := one_le_pow₀ (by linarith)
  unfold imhLow
  rw [div_le_one (by positivity)]
  nlinarith

section Det
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  [Nonempty p] [Nonempty n] {B : Matrix p p ℝ} {A : Matrix n n ℝ} {z : ℂ} {τ0 : ℝ}

/-- `m(z)` is the solution of the eigenvalue system of the library. -/
theorem mdet_eq_sDyson (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) :
    mdet B A z = DysonExistence.sDyson (Fintype.card n : ℝ)
      (show (cx B).IsHermitian from real_symmetric_matrix_hermitian B hB).eigenvalues
      (show (cx A).IsHermitian from real_symmetric_matrix_hermitian A hA).eigenvalues z := by
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have h := mdet_spec hB hA hz
  obtain ⟨him, hsol, -, -⟩ := DysonExistence.sDyson_spec
    (v := (show (cx B).IsHermitian from real_symmetric_matrix_hermitian B hB).eigenvalues)
    (d := (show (cx A).IsHermitian from real_symmetric_matrix_hermitian A hA).eigenvalues) hN hz
  exact Denominators.dyson_unique hN hz ((solvesDyson_iff hB hA hz h.1).mp h) hsol
    h.1 him

/-- Under bounds on the matrix norms and aspect ratio, every upper half-plane
parameter satisfies `|h(z)| ≤ 8 τ₀⁻² (1 + |z|)`. -/
theorem norm_h_le (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (hτ0 : 0 < τ0) (hτ1 : τ0 ≤ 1)
    (hnA : ‖cx A‖ ≤ τ0⁻¹) (hnB : ‖cx B‖ ≤ τ0⁻¹)
    (hy : (Fintype.card p : ℝ) / Fintype.card n ≤ τ0⁻¹) :
    ‖z - phi A (mdet B A z)‖ ≤ 8 * τ0⁻¹ ^ 2 * (1 + ‖z‖) := by
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hBh : (cx B).IsHermitian := real_symmetric_matrix_hermitian B hB
  have hAh : (cx A).IsHermitian := real_symmetric_matrix_hermitian A hA
  have hT : 1 ≤ τ0⁻¹ := (one_le_inv₀ hτ0).mpr hτ1
  have h := ProxyNorm.s2_bound (v := hBh.eigenvalues) (d := hAh.eigenvalues)
    hN hz (fun j => (HermitianEigenvalueBound.herm_eig_le_norm _ hBh j).trans hnB)
    (fun i => (HermitianEigenvalueBound.herm_eig_le_norm _ hAh i).trans hnA) (by linarith) (by linarith)
  rw [← mdet_eq_sDyson hB hA hz, ← phi_eq_cQA hAh (mdet_spec hB hA hz).1, norm_neg,
    div_self hN.ne'] at h
  have h1 := norm_sub_le z (phi A (mdet B A z))
  have h2 : (Fintype.card p : ℝ) / Fintype.card n * τ0⁻¹ ≤ τ0⁻¹ ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right hy (by linarith)
  have h3 : τ0⁻¹ ≤ τ0⁻¹ ^ 2 := le_self_pow₀ hT (by norm_num)
  have h4 : ‖z‖ ≤ τ0⁻¹ ^ 2 * ‖z‖ := le_mul_of_one_le_left (norm_nonneg z) (one_le_pow₀ hT)
  nlinarith [norm_nonneg z]

/-- If `‖B‖ + |h(z)| ≤ K`, then `Im m(z) ≥ (p/n) Im h(z) / K²`. -/
theorem im_mdet_ge (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) {K : ℝ}
    (hK : ‖cx B‖ + ‖z - phi A (mdet B A z)‖ ≤ K) :
    (Fintype.card p : ℝ) / Fintype.card n / K ^ 2 * (z - phi A (mdet B A z)).im ≤
      (mdet B A z).im := by
  have hBh : (cx B).IsHermitian := real_symmetric_matrix_hermitian B hB
  have hm := mdet_spec hB hA hz
  have hw := im_sub_phi_pos hA hz hm.1
  have e1 := trace_Mof_eq_pC (n := n) hBh hw
  rw [← hm.2] at e1
  set h := z - phi A (mdet B A z)
  rw [e1, Denominators.im_pC]
  refine mul_le_mul_of_nonneg_right ?_ hw.le
  have key : ∀ j, 1 / K ^ 2 ≤ 1 / ‖(hBh.eigenvalues j : ℂ) - h‖ ^ 2 := by
    intro j
    have h1 : 0 < ‖(hBh.eigenvalues j : ℂ) - h‖ :=
      hw.trans_le (DysonExistence.im_le_norm_sub j h)
    have h2 : ‖(hBh.eigenvalues j : ℂ) - h‖ ≤ K := by
      refine (norm_sub_le _ _).trans (le_trans ?_ hK)
      rw [Complex.norm_real, Real.norm_eq_abs]
      linarith [HermitianEigenvalueBound.herm_eig_le_norm _ hBh j]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ h1.le h2 2)
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => key j
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  calc _ = (Fintype.card n : ℝ)⁻¹ * ((Fintype.card p : ℝ) * (1 / K ^ 2)) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, one_div]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)

/-- The scalar solution satisfies `|m(z)| ≤ (p/n) / Im h(z)`. -/
theorem norm_mdet_le (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) :
    ‖mdet B A z‖ ≤ (Fintype.card p : ℝ) / Fintype.card n / (z - phi A (mdet B A z)).im := by
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hBh : (cx B).IsHermitian := real_symmetric_matrix_hermitian B hB
  have hm := mdet_spec hB hA hz
  have hw := im_sub_phi_pos hA hz hm.1
  have e1 := trace_Mof_eq_pC (n := n) hBh hw
  rw [← hm.2] at e1
  have h := DysonExistence.norm_pC_le (v := hBh.eigenvalues) hN hw
  rwa [← e1] at h

end Det

/-- Suppose the matrix norms are at most τ₀⁻¹ and the aspect ratio lies in
`[τ₀, τ₀⁻¹]`. For `0 < ω ≤ 1`, `Im z > 0`, `|z| ≤ 2τ⁻¹`, and `Im h(z) ≥ ω`,
the resolvent norm sum is at most `imhUp ω τ τ₀` and Im m is at least `imhLow ω τ τ₀`. -/
theorem Imh_criterion {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
    [Nonempty n] {B : Matrix p p ℝ} {A : Matrix n n ℝ} {z : ℂ} {ω τ τ0 : ℝ}
    (hB : Bᵀ = B) (hA : Aᵀ = A) (hτ0 : 0 < τ0) (hτ1 : τ0 ≤ 1)
    (hnA : ‖cx A‖ ≤ τ0⁻¹) (hnB : ‖cx B‖ ≤ τ0⁻¹)
    (hy0 : τ0 ≤ (Fintype.card p : ℝ) / Fintype.card n)
    (hy : (Fintype.card p : ℝ) / Fintype.card n ≤ τ0⁻¹)
    (hω : 0 < ω) (hω1 : ω ≤ 1) (hτ : 0 < τ) (hz : 0 < z.im) (hzτ : ‖z‖ ≤ 2 * τ⁻¹)
    (hh : ω ≤ (z - phi A (mdet B A z)).im) :
    ‖Mof B z (phi A (mdet B A z))‖ + ‖Rof A (mdet B A z)‖ ≤ imhUp ω τ τ0 ∧
      imhLow ω τ τ0 ≤ (mdet B A z).im := by
  have : Nonempty p := by
    rw [← not_isEmpty_iff]
    intro he
    rw [Fintype.card_eq_zero, Nat.cast_zero, zero_div] at hy0
    linarith
  have hHp := imhH_pos hτ hτ0
  have hT : 0 < τ0⁻¹ := inv_pos.mpr hτ0
  have hc := imhLow_pos hω hτ hτ0
  have hc1 := imhLow_le_one hω hω1 hτ hτ0 hτ1
  have hH : ‖z - phi A (mdet B A z)‖ ≤ imhH τ τ0 := by
    refine (norm_h_le hB hA hz hτ0 hτ1 hnA hnB hy).trans ?_
    unfold imhH
    gcongr
  have him : imhLow ω τ τ0 ≤ (mdet B A z).im := by
    refine le_trans ?_ (im_mdet_ge hB hA hz (add_le_add hnB hH))
    calc imhLow ω τ τ0 = τ0 / (τ0⁻¹ + imhH τ τ0) ^ 2 * ω := by unfold imhLow; ring
      _ ≤ _ := by gcongr
  refine ⟨?_, him⟩
  have hM : ‖Mof B z (phi A (mdet B A z))‖ ≤ ω⁻¹ := by
    have h1 := hermitian_shift_inverse_norm (cx B) (z - phi A (mdet B A z))
      (real_symmetric_matrix_hermitian B hB) (hω.trans_le hh)
    rw [sub_eq_add_neg, ← neg_smul, neg_sub] at h1
    exact h1.trans (inv_anti₀ hω hh)
  have hm : ‖mdet B A z‖ ≤ τ0⁻¹ / ω :=
    (norm_mdet_le hB hA hz).trans (div_le_div₀ hT.le hy hω hh)
  have hR := norm_Rof_le_of_im hA hc (by positivity : 0 < τ0⁻¹ / ω) him hm
  have e : imhLow ω τ τ0 / (2 * (τ0⁻¹ / ω)) = ω * τ0 * imhLow ω τ τ0 / 2 := by field_simp
  have h2 : ω * τ0 * imhLow ω τ τ0 ≤ 1 := by
    have h3 : ω * τ0 ≤ 1 := (mul_le_of_le_one_left hτ0.le hω1).trans hτ1
    exact (mul_le_of_le_one_left hc.le h3).trans hc1
  rw [e, min_eq_right (by linarith), inv_div] at hR
  exact add_le_add hM hR

end AnisotropicLocalLaws
