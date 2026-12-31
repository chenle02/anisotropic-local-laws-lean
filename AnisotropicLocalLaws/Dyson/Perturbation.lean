import AnisotropicLocalLaws.Stability.Core

/-! # Global bounds and scalar perturbations of deterministic resolvents

`R_perturbation` bounds the inverse of I + uA and the self-energy under a small perturbation.
`perturbation_core` controls both deterministic inverses with separate constants.
`global_bounds` bounds m, h, and Π under matrix norm and aspect ratio bounds.
`perturbation_bounds` gives an explicit neighborhood of m on which the inverses stay bounded.
-/

open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section Perturb
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ}

/-- If `‖N⁻¹‖ ≤ L` and `L |t| ‖X‖ ≤ 1/2`, then `N + tX` is invertible and its inverse has norm at
most `2L`. -/
theorem inv_add_smul_le {ι : Type*} [Fintype ι] [DecidableEq ι] {N X : Matrix ι ι ℂ}
    (hN : IsUnit N) {L : ℝ} (hL : ‖N⁻¹‖ ≤ L) {t : ℂ} (ht : L * (‖t‖ * ‖X‖) ≤ 1 / 2) :
    IsUnit (N + t • X) ∧ ‖(N + t • X)⁻¹‖ ≤ 2 * L := by
  have hL0 : 0 ≤ L := (norm_nonneg _).trans hL
  have hNN : N * N⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hN)
  have h1 : ‖t‖ * ‖N⁻¹ * X‖ ≤ 1 / 2 := by
    calc ‖t‖ * ‖N⁻¹ * X‖ ≤ ‖t‖ * (L * ‖X‖) := mul_le_mul_of_nonneg_left
          ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _)))
          (norm_nonneg _)
      _ = L * (‖t‖ * ‖X‖) := by ring
      _ ≤ 1 / 2 := ht
  obtain ⟨hu, hn⟩ := ScalarNetSpectrum.inv_one_add_norm_le (N⁻¹ * X) t h1
  have e : N + t • X = N * (1 + t • (N⁻¹ * X)) := by
    rw [mul_add, mul_one, Matrix.mul_smul, ← mul_assoc, hNN, one_mul]
  refine ⟨e ▸ hN.mul hu, ?_⟩
  rw [e, Matrix.mul_inv_rev]
  exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hn hL (norm_nonneg _) zero_le_two)

/-- If `‖(I + m₀A)⁻¹‖ ≤ L` and `2L‖A‖ |u - m₀| ≤ 1`, then I + uA is invertible,
its inverse has norm at most `2L`, and `|φ(u) - φ(m₀)| ≤ 2L²‖A‖² |u - m₀|`. -/
theorem R_perturbation {m₀ u : ℂ} {L : ℝ} (hm : IsUnit (1 + m₀ • cx A)) (hL : ‖Rof A m₀‖ ≤ L)
    (hu : ‖u - m₀‖ * (2 * L * ‖cx A‖) ≤ 1) :
    IsUnit (1 + u • cx A) ∧ ‖Rof A u‖ ≤ 2 * L ∧
      ‖phi A u - phi A m₀‖ ≤ 2 * L ^ 2 * ‖cx A‖ ^ 2 * ‖u - m₀‖ := by
  have hL0 : 0 ≤ L := (norm_nonneg _).trans hL
  have e : 1 + u • cx A = (1 + m₀ • cx A) + (u - m₀) • cx A := by
    rw [sub_smul]; abel
  obtain ⟨h1, h2⟩ := inv_add_smul_le (X := cx A) (t := u - m₀) hm hL (by linarith)
  rw [← e] at h1 h2
  refine ⟨h1, h2, ?_⟩
  have hX : ‖cx A * Rof A u * cx A * Rof A m₀‖ ≤ ‖cx A‖ * (2 * L) * ‖cx A‖ * L := by
    have k1 : ‖cx A * Rof A u‖ ≤ ‖cx A‖ * (2 * L) :=
      (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
    have k2 : ‖cx A * Rof A u * cx A‖ ≤ ‖cx A‖ * (2 * L) * ‖cx A‖ :=
      (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right k1 (norm_nonneg _))
    exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul k2 hL (norm_nonneg _) (by positivity))
  have hc : (Fintype.card n : ℝ)⁻¹ * (Fintype.card n : ℝ) ≤ 1 := inv_mul_le_one
  have hS : ‖Sfac2 A u m₀‖ ≤ ‖cx A‖ * (2 * L) * ‖cx A‖ * L := by
    refine (norm_ninv_trace_le' _).trans ?_
    rw [← mul_assoc]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans hX
  rw [phi_sub h1 hm, norm_mul, norm_sub_rev]
  calc ‖u - m₀‖ * ‖Sfac2 A u m₀‖ ≤ ‖u - m₀‖ * (‖cx A‖ * (2 * L) * ‖cx A‖ * L) :=
        mul_le_mul_of_nonneg_left hS (norm_nonneg _)
    _ = _ := by ring

/-- If `L > 0`, `‖(I + m₀A)⁻¹‖ ≤ L`, and `|u - m₀| ≤ (2L‖A‖)⁻¹`, then
the inverse norm at u is at most `2L` and the self-energy has the stated Lipschitz bound. -/
theorem R_perturbation_model {m₀ u : ℂ} {L : ℝ} (hm : IsUnit (1 + m₀ • cx A)) (hL0 : 0 < L)
    (hL : ‖Rof A m₀‖ ≤ L) (hu : ‖u - m₀‖ ≤ (2 * L * ‖cx A‖)⁻¹) :
    ‖Rof A u‖ ≤ 2 * L ∧ ‖phi A u - phi A m₀‖ ≤ 2 * L ^ 2 * ‖cx A‖ ^ 2 * ‖u - m₀‖ :=
  (R_perturbation hm hL ((mul_le_mul_of_nonneg_right hu (by positivity)).trans
    inv_mul_le_one)).2

/-- Bounds `‖A‖ ≤ a`, `‖R‖, ‖M‖ ≤ L` and the two stated smallness conditions
preserve invertibility at u, bound both inverses by `2L`, and control the self-energy shift. -/
theorem perturbation_core {z m u : ℂ} {a L : ℝ} (hR : IsUnit (1 + m • cx A))
    (hM : IsUnit (cx B + (phi A m - z) • (1 : Matrix p p ℂ))) (ha : ‖cx A‖ ≤ a)
    (hnR : ‖Rof A m‖ ≤ L) (hnM : ‖Mof B z (phi A m)‖ ≤ L)
    (hu1 : 2 * L * a * ‖u - m‖ ≤ 1) (hu2 : 4 * L ^ 3 * a ^ 2 * ‖u - m‖ ≤ 1) :
    IsUnit (1 + u • cx A) ∧ IsUnit (cx B + (phi A u - z) • (1 : Matrix p p ℂ)) ∧
      ‖Rof A u‖ ≤ 2 * L ∧ ‖Mof B z (phi A u)‖ ≤ 2 * L ∧
      ‖phi A u - phi A m‖ ≤ 2 * L ^ 2 * a ^ 2 * ‖u - m‖ := by
  have hL0 : 0 ≤ L := (norm_nonneg _).trans hnR
  have h1 : ‖u - m‖ * (2 * L * ‖cx A‖) ≤ 1 := by
    refine le_trans ?_ hu1
    calc _ ≤ ‖u - m‖ * (2 * L * a) := by gcongr
      _ = _ := by ring
  obtain ⟨k1, k2, k3⟩ := R_perturbation hR hnR h1
  have k4 : ‖phi A u - phi A m‖ ≤ 2 * L ^ 2 * a ^ 2 * ‖u - m‖ := k3.trans (by gcongr)
  have e : cx B + (phi A u - z) • (1 : Matrix p p ℂ) =
      (cx B + (phi A m - z) • 1) + (phi A u - phi A m) • 1 := by
    rw [add_assoc, ← add_smul]; congr 2; ring
  have h2 : L * (‖phi A u - phi A m‖ * ‖(1 : Matrix p p ℂ)‖) ≤ 1 / 2 := by
    calc _ ≤ L * (2 * L ^ 2 * a ^ 2 * ‖u - m‖ * 1) := by
          gcongr; exact matrix_identity_norm_le_one
      _ = 4 * L ^ 3 * a ^ 2 * ‖u - m‖ / 2 := by ring
      _ ≤ 1 / 2 := by linarith
  obtain ⟨k5, k6⟩ := inv_add_smul_le hM hnM h2
  rw [← e] at k5 k6
  exact ⟨k1, k5, k2, k6, k4⟩

end Perturb

section Global
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ} {z : ℂ} {τ₀ : ℝ}

omit [DecidableEq p] [DecidableEq n] in
/-- `0 < τ₀ ≤ p/n` gives `p, n ≥ 1`. -/
theorem nonempty_of_aspect (hτ : 0 < τ₀) (hy : τ₀ ≤ (Fintype.card p : ℝ) / Fintype.card n) :
    Nonempty p ∧ Nonempty n := by
  have h : (0 : ℝ) < (Fintype.card p : ℝ) / Fintype.card n := hτ.trans_le hy
  constructor
  · by_contra hc
    rw [not_nonempty_iff] at hc
    simp at h
  · by_contra hc
    rw [not_nonempty_iff] at hc
    simp at h

variable [Nonempty p] [Nonempty n]

/-- The transformed parameter satisfies `Im h(z) ≥ Im z`. -/
theorem im_h_ge (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) :
    z.im ≤ (z - phi A (mdet B A z)).im := by
  rw [Complex.sub_im]
  linarith [phi_im_nonpos hA (mdet_spec hB hA hz).1]

/-- The scalar solution satisfies `|m(z)| ≤ (p/n) / Im h(z)`. -/
theorem norm_mdet_le_div (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) :
    ‖mdet B A z‖ ≤ (Fintype.card p : ℝ) / Fintype.card n / (z - phi A (mdet B A z)).im := by
  have hs := mdet_spec hB hA hz
  have hh := im_sub_phi_pos hA hz hs.1
  have h1 := hermitian_shift_inverse_norm (cx B) _ (real_symmetric_matrix_hermitian B hB) hh
  rw [sub_eq_add_neg, ← neg_smul, neg_sub] at h1
  calc ‖mdet B A z‖ = ‖ninv n * Matrix.trace (Mof B z (phi A (mdet B A z)))‖ := by rw [← hs.2]
    _ ≤ (Fintype.card n : ℝ)⁻¹ * ((Fintype.card p : ℝ) * ‖Mof B z (phi A (mdet B A z))‖) :=
        norm_ninv_trace_le' _
    _ ≤ (Fintype.card n : ℝ)⁻¹ * ((Fintype.card p : ℝ) * (z - phi A (mdet B A z)).im⁻¹) := by
        gcongr; exact h1
    _ = _ := by rw [div_eq_mul_inv, div_eq_mul_inv]; ring

/-- An upper aspect ratio bound gives `(p/n) / Im h(z) ≤ 1 / (τ₀ Im z)`. -/
theorem div_im_h_le (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im)
    (hyU : (Fintype.card p : ℝ) / Fintype.card n ≤ τ₀⁻¹) :
    (Fintype.card p : ℝ) / Fintype.card n / (z - phi A (mdet B A z)).im ≤ 1 / (τ₀ * z.im) := by
  have h := im_h_ge hB hA hz
  have h0 : 0 ≤ τ₀⁻¹ := le_trans (by positivity) hyU
  calc _ ≤ τ₀⁻¹ / z.im := by gcongr
    _ = _ := by rw [one_div, mul_inv, div_eq_mul_inv]

/-- Norm and aspect ratio bounds imply `|h(z)| ≤ 4τ₀⁻² (1 + |z|)`. -/
theorem norm_hdet_le (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (hτ : 0 < τ₀) (hτ1 : τ₀ ≤ 1)
    (hnA : ‖cx A‖ ≤ τ₀⁻¹) (hnB : ‖cx B‖ ≤ τ₀⁻¹)
    (hyU : (Fintype.card p : ℝ) / Fintype.card n ≤ τ₀⁻¹) :
    ‖z - phi A (mdet B A z)‖ ≤ 4 * τ₀⁻¹ ^ 2 * (1 + ‖z‖) := by
  have hs := mdet_spec hB hA hz
  have hh := im_sub_phi_pos hA hz hs.1
  set m := mdet B A z
  set h := z - phi A m with hdef
  set y : ℝ := (Fintype.card p : ℝ) / Fintype.card n with hy
  set T := τ₀⁻¹
  have hT : 1 ≤ T := (one_le_inv₀ hτ).mpr hτ1
  have hT2 : T ≤ T ^ 2 := by nlinarith
  have hz0 := norm_nonneg z
  have hy0 : 0 ≤ y := by positivity
  have hrhs : 4 * T ^ 2 ≤ 4 * T ^ 2 * (1 + ‖z‖) := by nlinarith [mul_nonneg (sq_nonneg T) hz0]
  have hh0 : h ≠ 0 := fun h0 => by rw [h0] at hh; simp at hh
  have hn0 : 0 < ‖h‖ := norm_pos_iff.mpr hh0
  by_cases c1 : ‖h‖ ≤ 2 * ‖cx B‖
  · nlinarith
  by_cases c2 : ‖h‖ ≤ 4 * y * ‖cx A‖
  · have : y * ‖cx A‖ ≤ T * T := mul_le_mul hyU hnA (norm_nonneg _) (by linarith)
    nlinarith
  push Not at c1 c2
  -- `‖M‖ ≤ 2/|h|`
  have hN : IsUnit ((-h) • (1 : Matrix p p ℂ)) :=
    (isUnit_one : IsUnit (1 : Matrix p p ℂ)).smul (Units.mk0 (-h) (neg_ne_zero.mpr hh0))
  have hNi : ‖((-h) • (1 : Matrix p p ℂ))⁻¹‖ ≤ ‖h‖⁻¹ := by
    have e : ((-h) • (1 : Matrix p p ℂ))⁻¹ = (-h)⁻¹ • 1 := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.smul_mul, one_mul, smul_smul, mul_inv_cancel₀ (neg_ne_zero.mpr hh0), one_smul]
    rw [e, norm_smul, norm_inv, norm_neg]
    exact mul_le_of_le_one_right (by positivity) matrix_identity_norm_le_one
  have hM : ‖Mof B z (phi A m)‖ ≤ 2 * ‖h‖⁻¹ := by
    have h1 := (inv_add_smul_le (X := cx B) (t := 1) hN hNi (by
      rw [norm_one, one_mul, inv_mul_le_iff₀ hn0]; linarith)).2
    have e : (-h) • (1 : Matrix p p ℂ) + (1 : ℂ) • cx B = cx B + (phi A m - z) • 1 := by
      rw [one_smul, add_comm, hdef, neg_sub]
    rwa [e] at h1
  -- `|m| ‖A‖ ≤ 1/2`
  have hm : ‖m‖ * ‖cx A‖ ≤ 1 / 2 := by
    have h1 : ‖m‖ ≤ y * (2 * ‖h‖⁻¹) := by
      calc ‖m‖ = ‖ninv n * Matrix.trace (Mof B z (phi A m))‖ := by rw [← hs.2]
        _ ≤ (Fintype.card n : ℝ)⁻¹ * ((Fintype.card p : ℝ) * ‖Mof B z (phi A m)‖) :=
            norm_ninv_trace_le' _
        _ ≤ (Fintype.card n : ℝ)⁻¹ * ((Fintype.card p : ℝ) * (2 * ‖h‖⁻¹)) := by gcongr
        _ = _ := by rw [hy, div_eq_mul_inv]; ring
    calc ‖m‖ * ‖cx A‖ ≤ y * (2 * ‖h‖⁻¹) * ‖cx A‖ := by gcongr
      _ = ‖h‖⁻¹ * (4 * y * ‖cx A‖) / 2 := by ring
      _ ≤ ‖h‖⁻¹ * ‖h‖ / 2 := by gcongr
      _ = 1 / 2 := by rw [inv_mul_cancel₀ hn0.ne']
  have hR : ‖Rof A m‖ ≤ 2 := (ScalarNetSpectrum.inv_one_add_norm_le (cx A) m hm).2
  have hq : ‖phi A m‖ ≤ T * 2 :=
    (norm_phi_le m).trans (mul_le_mul hnA hR (norm_nonneg _) (by linarith))
  have hf := norm_sub_le z (phi A m)
  have hz1 : ‖z‖ ≤ T ^ 2 * ‖z‖ := le_mul_of_one_le_left hz0 (by nlinarith)
  nlinarith

/-- Under norm and aspect ratio bounds, `‖M‖ + ‖R‖ ≤ ϑ⁻¹` with `0 < ϑ ≤ 1`
implies `‖Π(z)‖ ≤ 4τ₀⁻²ϑ⁻²`. -/
theorem norm_Pimat_le (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (hτ : 0 < τ₀) (hτ1 : τ₀ ≤ 1)
    (hnA : ‖cx A‖ ≤ τ₀⁻¹) (hyU : (Fintype.card p : ℝ) / Fintype.card n ≤ τ₀⁻¹) {ϑ : ℝ}
    (hϑ : 0 < ϑ) (hϑ1 : ϑ ≤ 1)
    (hMR : ‖Mof B z (phi A (mdet B A z))‖ + ‖Rof A (mdet B A z)‖ ≤ ϑ⁻¹) :
    ‖Pimat B A z (mdet B A z)‖ ≤ 4 * τ₀⁻¹ ^ 2 * ϑ⁻¹ ^ 2 := by
  have hs := mdet_spec hB hA hz
  set m := mdet B A z
  set M := Mof B z (phi A m) with hMdef
  set R := Rof A m with hRdef
  set T := τ₀⁻¹
  set t := ϑ⁻¹
  have hT : 1 ≤ T := (one_le_inv₀ hτ).mpr hτ1
  have ht : 1 ≤ t := (one_le_inv₀ hϑ).mpr hϑ1
  have hM0 := norm_nonneg M
  have hR0 := norm_nonneg R
  have hm : ‖m‖ ≤ T * t := by
    calc ‖m‖ = ‖ninv n * Matrix.trace M‖ := by rw [hMdef, ← hs.2]
      _ ≤ (Fintype.card n : ℝ)⁻¹ * ((Fintype.card p : ℝ) * ‖M‖) := norm_ninv_trace_le' _
      _ = (Fintype.card p : ℝ) / Fintype.card n * ‖M‖ := by rw [div_eq_mul_inv]; ring
      _ ≤ T * t := mul_le_mul hyU (by linarith) hM0 (by linarith)
  have hRt : ‖R‖ ≤ t := by linarith
  have hAR : ‖-(cx A * R)‖ ≤ T * t ^ 2 := by
    rw [norm_neg]
    calc _ ≤ ‖cx A‖ * ‖R‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ T * t := mul_le_mul hnA hRt hR0 (by linarith)
      _ ≤ T * t ^ 2 := by gcongr; nlinarith
  have hmR : ‖m • R‖ ≤ T * t ^ 2 := by
    rw [norm_smul]
    calc _ ≤ T * t * t := mul_le_mul hm hRt hR0 (by positivity)
      _ = _ := by ring
  have hoff : ‖(Matrix.fromBlocks 0 R R 0 : Matrix (n ⊕ n) (n ⊕ n) ℂ)‖ ≤ T * t ^ 2 := by
    have e : (Matrix.fromBlocks 0 R R 0 : Matrix (n ⊕ n) (n ⊕ n) ℂ) =
        Matrix.fromBlocks R 0 0 R * Matrix.fromBlocks 0 1 1 0 := by
      simp [Matrix.fromBlocks_multiply]
    rw [e]
    calc _ ≤ _ := Matrix.l2_opNorm_mul _ _
      _ ≤ t * 1 := mul_le_mul (blockDiagonal_norm_le _ _ t (by linarith) hRt hRt)
          auxiliary_swap_norm_le_one (norm_nonneg _) (by linarith)
      _ ≤ T * t ^ 2 := by nlinarith
  have hlow : ‖(Matrix.fromBlocks (-(cx A * R)) R R (m • R) : Matrix (n ⊕ n) (n ⊕ n) ℂ)‖ ≤
      2 * (T * t ^ 2) := by
    have e : (Matrix.fromBlocks (-(cx A * R)) R R (m • R) : Matrix (n ⊕ n) (n ⊕ n) ℂ) =
        Matrix.fromBlocks (-(cx A * R)) 0 0 (m • R) + Matrix.fromBlocks 0 R R 0 := by
      simp [Matrix.fromBlocks_add]
    rw [e]
    have := blockDiagonal_norm_le (-(cx A * R)) (m • R) (T * t ^ 2) (by positivity) hAR hmR
    linarith [norm_add_le (Matrix.fromBlocks (-(cx A * R)) 0 0 (m • R))
      (Matrix.fromBlocks 0 R R 0 : Matrix (n ⊕ n) (n ⊕ n) ℂ)]
  have h2 : T * t ^ 2 ≤ T ^ 2 * t ^ 2 := by gcongr; nlinarith
  have h0 : 0 ≤ T * t ^ 2 := by positivity
  have h3 : ‖M‖ ≤ 2 * (T * t ^ 2) := by
    have : t ≤ T * t ^ 2 := by nlinarith
    linarith
  exact (blockDiagonal_norm_le _ _ _ (by positivity) h3 hlow).trans (by linarith)

omit [Nonempty p] [Nonempty n] in
/-- Norm and aspect ratio bounds give `Im h ≥ Im z`, `|m| ≤ (p/n) / Im h`,
`(p/n) / Im h ≤ 1 / (τ₀ Im z)`, and `|h| ≤ 4τ₀⁻² (1 + |z|)`.
If `‖M‖ + ‖R‖ ≤ ϑ⁻¹` with `0 < ϑ ≤ 1`, they also give `‖Π‖ ≤ 4τ₀⁻²ϑ⁻²`. -/
theorem global_bounds (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (hτ : 0 < τ₀) (hτ1 : τ₀ ≤ 1)
    (hnA : ‖cx A‖ ≤ τ₀⁻¹) (hnB : ‖cx B‖ ≤ τ₀⁻¹)
    (hyL : τ₀ ≤ (Fintype.card p : ℝ) / Fintype.card n)
    (hyU : (Fintype.card p : ℝ) / Fintype.card n ≤ τ₀⁻¹) :
    z.im ≤ (z - phi A (mdet B A z)).im ∧
      ‖mdet B A z‖ ≤ (Fintype.card p : ℝ) / Fintype.card n / (z - phi A (mdet B A z)).im ∧
      (Fintype.card p : ℝ) / Fintype.card n / (z - phi A (mdet B A z)).im ≤ 1 / (τ₀ * z.im) ∧
      ‖z - phi A (mdet B A z)‖ ≤ 4 * τ₀⁻¹ ^ 2 * (1 + ‖z‖) ∧
      ∀ ϑ : ℝ, 0 < ϑ → ϑ ≤ 1 →
        ‖Mof B z (phi A (mdet B A z))‖ + ‖Rof A (mdet B A z)‖ ≤ ϑ⁻¹ →
        ‖Pimat B A z (mdet B A z)‖ ≤ 4 * τ₀⁻¹ ^ 2 * ϑ⁻¹ ^ 2 := by
  obtain ⟨_, _⟩ := nonempty_of_aspect hτ hyL
  exact ⟨im_h_ge hB hA hz, norm_mdet_le_div hB hA hz, div_im_h_le hB hA hz hyU,
    norm_hdet_le hB hA hz hτ hτ1 hnA hnB hyU,
    fun ϑ h0 h1 h2 => norm_Pimat_le hB hA hz hτ hτ1 hnA hyU h0 h1 h2⟩

/-- Under the stated norm bounds, `‖M(z)‖ + ‖R(z)‖ ≤ ϑ⁻¹` and
`|u - m(z)| ≤ τ₀²ϑ³ / 4` preserve both inverses. Their norms sum to at most `4/ϑ`,
and `|φ(u) - φ(m(z))| ≤ 2τ₀⁻²ϑ⁻² |u - m(z)|`. -/
theorem perturbation_bounds (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (hτ : 0 < τ₀)
    (hτ1 : τ₀ ≤ 1) (hnA : ‖cx A‖ ≤ τ₀⁻¹) {ϑ : ℝ} (hϑ : 0 < ϑ) (hϑ1 : ϑ ≤ 1)
    (hMR : ‖Mof B z (phi A (mdet B A z))‖ + ‖Rof A (mdet B A z)‖ ≤ ϑ⁻¹) {u : ℂ}
    (hu : ‖u - mdet B A z‖ ≤ τ₀ ^ 2 * ϑ ^ 3 / 4) :
    IsUnit (1 + u • cx A) ∧ IsUnit (cx B + (phi A u - z) • (1 : Matrix p p ℂ)) ∧
      ‖Rof A u‖ + ‖Mof B z (phi A u)‖ ≤ 4 / ϑ ∧
      ‖phi A u - phi A (mdet B A z)‖ ≤ 2 / (τ₀ ^ 2 * ϑ ^ 2) * ‖u - mdet B A z‖ := by
  have hs := mdet_spec hB hA hz
  have hM0 := norm_nonneg (Mof B z (phi A (mdet B A z)))
  have hR0 := norm_nonneg (Rof A (mdet B A z))
  have h1 : 2 * ϑ⁻¹ * τ₀⁻¹ * ‖u - mdet B A z‖ ≤ 1 := by
    calc _ ≤ 2 * ϑ⁻¹ * τ₀⁻¹ * (τ₀ ^ 2 * ϑ ^ 3 / 4) := by gcongr
      _ = τ₀ * ϑ ^ 2 / 2 := by field_simp; ring
      _ ≤ 1 * 1 ^ 2 / 2 := by gcongr
      _ ≤ 1 := by norm_num
  have h2 : 4 * ϑ⁻¹ ^ 3 * τ₀⁻¹ ^ 2 * ‖u - mdet B A z‖ ≤ 1 := by
    calc _ ≤ 4 * ϑ⁻¹ ^ 3 * τ₀⁻¹ ^ 2 * (τ₀ ^ 2 * ϑ ^ 3 / 4) := by gcongr
      _ = 1 := by field_simp
  obtain ⟨k1, k2, k3, k4, k5⟩ := perturbation_core (isUnit_one_add_smul hA hs.1)
    (isUnit_Mof_of_im hB hA hz hs.1) hnA (by linarith) (by linarith) h1 h2
  refine ⟨k1, k2, ?_, k5.trans (le_of_eq ?_)⟩
  · calc _ ≤ 2 * ϑ⁻¹ + 2 * ϑ⁻¹ := add_le_add k3 k4
      _ = 4 / ϑ := by rw [div_eq_mul_inv]; ring
  · field_simp

end Global

end AnisotropicLocalLaws
