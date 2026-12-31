import AnisotropicLocalLaws.Dyson.ExistsUnique
import AnisotropicLocalLaws.Resolvent.DerivativeBounds

/-! # Deterministic equivalent bounds and model assumptions

`DetBounds` collects deterministic inverse and coefficient bounds at one spectral point.
`im_Pi_eq` factors the imaginary part of the deterministic equivalent.
`Model.standing` derives resolvent estimates from the model assumptions.
-/


open MeasureTheory Filter
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section Det
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]

theorem norm_entry_le {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (a b : ι) :
    ‖M a b‖ ≤ ‖M‖ := by
  have h := vectorEnergy_mulVec_le M (Pi.single b 1) ‖M‖ (norm_nonneg _) le_rfl
  have h1 : vectorEnergy (Pi.single b (1 : ℂ) : ι → ℂ) = 1 := by
    unfold vectorEnergy
    rw [Finset.sum_eq_single b (fun c _ hc => by simp [hc]) (by simp)]
    simp
  have h2 : ‖M a b‖ ^ 2 ≤ vectorEnergy (M *ᵥ Pi.single b 1) := by
    have := Finset.single_le_sum (f := fun c => ‖(M *ᵥ Pi.single b 1) c‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
    rw [Matrix.mulVec_single_one] at this ⊢
    exact this
  rw [h1, mul_one] at h
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h2.trans h)

theorem norm_trace_le {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    ‖Matrix.trace M‖ ≤ (Fintype.card ι : ℝ) * ‖M‖ := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => norm_entry_le M i i).trans ?_)
  simp

/-- The squared Hilbert-Schmidt norm. -/
noncomputable def hs2 {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) : ℝ := ∑ a, ∑ b, ‖M a b‖ ^ 2

theorem trace_mul_conjTranspose_eq {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) :
    Matrix.trace (M * Mᴴ) = (hs2 M : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, hs2]
  push_cast
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Complex.mul_conj' _

/-- If `L M = 1` then `p ≤ ‖L‖² ‖M‖²_{HS}`. -/
theorem card_le_hs2 {ι : Type*} [Fintype ι] [DecidableEq ι] {L M : Matrix ι ι ℂ}
    (h : L * M = 1) : (Fintype.card ι : ℝ) ≤ ‖L‖ ^ 2 * hs2 M := by
  have h1 : ∀ b : ι, (1 : ℝ) ≤ ‖L‖ ^ 2 * ∑ a, ‖M a b‖ ^ 2 := by
    intro b
    have h2 := vectorEnergy_mulVec_le L (M *ᵥ Pi.single b 1) ‖L‖ (norm_nonneg _) le_rfl
    rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec, Matrix.mulVec_single_one] at h2
    have h3 : vectorEnergy (Pi.single b (1 : ℂ) : ι → ℂ) = 1 := by
      unfold vectorEnergy
      rw [Finset.sum_eq_single b (fun c _ hc => by simp [hc]) (by simp)]
      simp
    rw [h3] at h2
    exact h2
  calc (Fintype.card ι : ℝ) = ∑ _b : ι, (1 : ℝ) := by simp
    _ ≤ ∑ b, ‖L‖ ^ 2 * ∑ a, ‖M a b‖ ^ 2 := Finset.sum_le_sum fun b _ => h1 b
    _ = _ := by rw [← Finset.mul_sum, hs2, Finset.sum_comm]

variable {B : Matrix p p ℝ} {A : Matrix n n ℝ} {z m : ℂ}

/-- `Im m = Im h · n⁻¹ ‖M‖²_{HS}`, with `h = z - φ(m)`. -/
theorem im_m_eq (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (h : SolvesDyson B A z m) :
    m.im = (z - phi A m).im * ((Fintype.card n : ℝ)⁻¹ * hs2 (Mof B z (phi A m))) := by
  have hw := im_sub_phi_pos hA hz h.1
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_shift hB hw)
  set q := phi A m
  set L := cx B + (q - z) • (1 : Matrix p p ℂ) with hL
  have hM : Mof B z q = L⁻¹ := rfl
  have r1 : L * L⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
  have r2 : L⁻¹ * L = 1 := Matrix.nonsing_inv_mul _ hu
  have hLs : Lᴴ - L = ((z - q) - star (z - q)) • (1 : Matrix p p ℂ) := by
    rw [hL, Matrix.conjTranspose_add, real_symmetric_matrix_hermitian B hB,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_one, add_sub_add_left_eq_sub, ← sub_smul]
    congr 1
    simp only [star_sub]
    ring
  have r3 : Lᴴ * (L⁻¹)ᴴ = 1 := by rw [← Matrix.conjTranspose_mul, r2, Matrix.conjTranspose_one]
  have key : L⁻¹ - (L⁻¹)ᴴ = ((z - q) - star (z - q)) • (L⁻¹ * (L⁻¹)ᴴ) := by
    calc L⁻¹ - (L⁻¹)ᴴ = L⁻¹ * (Lᴴ * (L⁻¹)ᴴ) - (L⁻¹ * L) * (L⁻¹)ᴴ := by
          rw [r3, r2, mul_one, one_mul]
      _ = L⁻¹ * (Lᴴ - L) * (L⁻¹)ᴴ := by simp only [mul_sub, sub_mul, mul_assoc]
      _ = _ := by rw [hLs, Matrix.mul_smul, Matrix.smul_mul, mul_one]
  have ht := congrArg Matrix.trace key
  rw [Matrix.trace_sub, Matrix.trace_conjTranspose, Matrix.trace_smul,
    trace_mul_conjTranspose_eq] at ht
  have hi := congrArg Complex.im ht
  simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, smul_eq_mul,
    Complex.im_mul_ofReal] at hi
  have hm := congrArg Complex.im h.2
  rw [ninv_eq_ofReal, Complex.im_ofReal_mul, hM] at hm
  rw [hm, hM, Complex.sub_im]
  linear_combination (Fintype.card n : ℝ)⁻¹ * hi / 2

/-- `|φ(m)| ≤ ‖A‖ ‖R‖`. -/
theorem norm_phi_le [Nonempty n] (u : ℂ) : ‖phi A u‖ ≤ ‖cx A‖ * ‖Rof A u‖ := by
  have hn : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  rw [phi, norm_mul, ninv, norm_inv, Complex.norm_natCast]
  calc (Fintype.card n : ℝ)⁻¹ * ‖Matrix.trace (cx A * Rof A u)‖
      ≤ (Fintype.card n : ℝ)⁻¹ * ((Fintype.card n : ℝ) * ‖cx A * Rof A u‖) :=
        mul_le_mul_of_nonneg_left (norm_trace_le _) (by positivity)
    _ = ‖cx A * Rof A u‖ := by field_simp
    _ ≤ _ := Matrix.l2_opNorm_mul _ _

/-- Deterministic bounds on `B`, `A`, `z` and the resolvent matrices at a scalar solution `m`, with
constant `K`. -/
structure DetBounds (B : Matrix p p ℝ) (A : Matrix n n ℝ) (z m : ℂ) (K : ℝ) : Prop where
  one_le : 1 ≤ K
  symm_B : Bᵀ = B
  symm_A : Aᵀ = A
  im_z : 0 < z.im
  solves : SolvesDyson B A z m
  aspect : (Fintype.card p : ℝ) ≤ K * Fintype.card n
  aspect_low : (Fintype.card n : ℝ) ≤ K * Fintype.card p
  norm_A : ‖cx A‖ ≤ K
  norm_B : ‖cx B‖ ≤ K
  norm_z : ‖z‖ ≤ K
  norm_M : ‖Mof B z (phi A m)‖ ≤ K
  norm_R : ‖Rof A m‖ ≤ K

variable {K : ℝ}

theorem DetBounds.norm_phi [Nonempty n] (H : DetBounds B A z m K) : ‖phi A m‖ ≤ K ^ 2 := by
  have h0 := H.one_le
  calc _ ≤ _ := norm_phi_le m
    _ ≤ K * K := mul_le_mul H.norm_A H.norm_R (norm_nonneg _) (by linarith)
    _ = _ := by ring

/-- `|m| ≤ K²`. -/
theorem DetBounds.norm_m [Nonempty n] (H : DetBounds B A z m K) : ‖m‖ ≤ K ^ 2 := by
  have h0 := H.one_le
  have hn : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  rw [H.solves.2, norm_mul, ninv, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hn]
  calc _ ≤ (Fintype.card p : ℝ) * ‖Mof B z (phi A m)‖ := norm_trace_le _
    _ ≤ (K * Fintype.card n) * K :=
        mul_le_mul H.aspect H.norm_M (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- **`Im h ≤ 9K⁵ Im m`**, with `h = z - φ(m)`; no regularity is used. -/
theorem DetBounds.im_h_le [Nonempty n] (H : DetBounds B A z m K) :
    (z - phi A m).im ≤ 9 * K ^ 5 * m.im := by
  have h0 := H.one_le
  have hK : 0 < K := by linarith
  have hn : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hw := im_sub_phi_pos H.symm_A H.im_z H.solves.1
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_shift H.symm_B hw)
  have h1 := card_le_hs2 (Matrix.mul_nonsing_inv _ hu)
  have h2 : ‖cx B + (phi A m - z) • (1 : Matrix p p ℂ)‖ ≤ 3 * K ^ 2 := by
    have h3 : ‖(phi A m - z) • (1 : Matrix p p ℂ)‖ ≤ K ^ 2 + K := by
      rw [norm_smul]
      refine (mul_le_of_le_one_right (norm_nonneg _) matrix_identity_norm_le_one).trans ?_
      exact (norm_sub_le _ _).trans (add_le_add H.norm_phi H.norm_z)
    have h4 := norm_add_le (cx B) ((phi A m - z) • (1 : Matrix p p ℂ))
    have h5 := H.norm_B
    nlinarith
  have hs0 : 0 ≤ hs2 (Mof B z (phi A m)) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h6 : (Fintype.card p : ℝ) ≤ 9 * K ^ 4 * hs2 (Mof B z (phi A m)) := by
    refine h1.trans ?_
    change _ * hs2 (Mof B z (phi A m)) ≤ _
    refine mul_le_mul_of_nonneg_right ?_ hs0
    calc _ ≤ (3 * K ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      _ = _ := by ring
  have h7 : 1 ≤ 9 * K ^ 5 * ((Fintype.card n : ℝ)⁻¹ * hs2 (Mof B z (phi A m))) := by
    have h8 : (Fintype.card n : ℝ) ≤ 9 * K ^ 5 * hs2 (Mof B z (phi A m)) := by
      refine H.aspect_low.trans ((mul_le_mul_of_nonneg_left h6 hK.le).trans (le_of_eq ?_))
      ring
    calc (1 : ℝ) = (Fintype.card n : ℝ)⁻¹ * Fintype.card n := by field_simp
      _ ≤ (Fintype.card n : ℝ)⁻¹ * (9 * K ^ 5 * hs2 (Mof B z (phi A m))) :=
          mul_le_mul_of_nonneg_left h8 (by positivity)
      _ = _ := by ring
  have h9 := im_m_eq H.symm_B H.symm_A H.im_z H.solves
  calc (z - phi A m).im = (z - phi A m).im * 1 := (mul_one _).symm
    _ ≤ (z - phi A m).im *
        (9 * K ^ 5 * ((Fintype.card n : ℝ)⁻¹ * hs2 (Mof B z (phi A m)))) :=
          mul_le_mul_of_nonneg_left h7 hw.le
    _ = 9 * K ^ 5 * m.im := by rw [h9]; ring

/-- The spectral height is at most the imaginary part of `z - phi A m`. -/
theorem DetBounds.eta_le_im_h (H : DetBounds B A z m K) : z.im ≤ (z - phi A m).im := by
  rw [Complex.sub_im]
  linarith [phi_im_nonpos H.symm_A H.solves.1]

/-- The deterministic equivalent has norm at most `2*K^3`. -/
theorem DetBounds.norm_Pi [Nonempty n] (H : DetBounds B A z m K) :
    ‖Pimat B A z m‖ ≤ 2 * K ^ 3 := by
  have h0 := H.one_le
  have hK : 0 < K := by linarith
  have k1 : K ≤ K ^ 3 := le_self_pow₀ h0 (by norm_num)
  have k2 : K ^ 2 ≤ K ^ 3 := pow_le_pow_right₀ h0 (by norm_num)
  have hAR : ‖-(cx A * Rof A m)‖ ≤ K ^ 3 := by
    rw [norm_neg]
    calc _ ≤ _ := Matrix.l2_opNorm_mul _ _
      _ ≤ K * K := mul_le_mul H.norm_A H.norm_R (norm_nonneg _) hK.le
      _ = K ^ 2 := by ring
      _ ≤ _ := k2
  have hmR : ‖m • Rof A m‖ ≤ K ^ 3 := by
    rw [norm_smul]
    calc _ ≤ K ^ 2 * K := mul_le_mul H.norm_m H.norm_R (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hoff : ‖(Matrix.fromBlocks 0 (Rof A m) (Rof A m) 0 : Matrix (n ⊕ n) (n ⊕ n) ℂ)‖ ≤ K := by
    have e : (Matrix.fromBlocks 0 (Rof A m) (Rof A m) 0 : Matrix (n ⊕ n) (n ⊕ n) ℂ) =
        Matrix.fromBlocks (Rof A m) 0 0 (Rof A m) * Matrix.fromBlocks 0 1 1 0 := by
      simp [Matrix.fromBlocks_multiply]
    rw [e]
    calc _ ≤ _ := Matrix.l2_opNorm_mul _ _
      _ ≤ K * 1 := mul_le_mul (blockDiagonal_norm_le _ _ K hK.le H.norm_R H.norm_R)
          auxiliary_swap_norm_le_one (norm_nonneg _) hK.le
      _ = K := mul_one K
  have hlow : ‖(Matrix.fromBlocks (-(cx A * Rof A m)) (Rof A m) (Rof A m) (m • Rof A m) :
      Matrix (n ⊕ n) (n ⊕ n) ℂ)‖ ≤ 2 * K ^ 3 := by
    have e : (Matrix.fromBlocks (-(cx A * Rof A m)) (Rof A m) (Rof A m) (m • Rof A m) :
        Matrix (n ⊕ n) (n ⊕ n) ℂ) = Matrix.fromBlocks (-(cx A * Rof A m)) 0 0 (m • Rof A m) +
          Matrix.fromBlocks 0 (Rof A m) (Rof A m) 0 := by
      simp [Matrix.fromBlocks_add]
    rw [e]
    have := blockDiagonal_norm_le (-(cx A * Rof A m)) (m • Rof A m) (K ^ 3) (by positivity) hAR hmR
    linarith [norm_add_le (Matrix.fromBlocks (-(cx A * Rof A m)) 0 0 (m • Rof A m))
      (Matrix.fromBlocks 0 (Rof A m) (Rof A m) 0 : Matrix (n ⊕ n) (n ⊕ n) ℂ)]
  exact blockDiagonal_norm_le _ _ _ (by positivity) (by linarith [H.norm_M]) hlow

/-- **`Im Π = Π diag(Im h, Im m, 0) Π*`.** -/
theorem im_Pi_eq (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (h : SolvesDyson B A z m) :
    matrixImaginaryPart (Pimat B A z m) =
      Pimat B A z m * diag3 ((z - phi A m).im : ℂ) (m.im : ℂ) * (Pimat B A z m)ᴴ := by
  set P := Pimat B A z m with hP
  set N : Matrix (Idx p n) (Idx p n) ℂ := L0 B A z - diag3 (-phi A m) m with hN
  have r1 : N * P = 1 := L0_sub_mul_PiOf hB hA h.1 (im_sub_phi_pos hA hz h.1)
  have r2 : P * N = 1 := mul_eq_one_comm.mp r1
  have r3 : Nᴴ * Pᴴ = 1 := by rw [← Matrix.conjTranspose_mul, r2, Matrix.conjTranspose_one]
  have hd : ∀ a b : ℂ, (diag3 a b : Matrix (Idx p n) (Idx p n) ℂ)ᴴ = diag3 (star a) (star b) := by
    intro a b
    simp [diag3, Matrix.fromBlocks_conjTranspose]
  have hL : (L0 B A z : Matrix (Idx p n) (Idx p n) ℂ)ᴴ - L0 B A z = (z - star z) • P1 :=
    originalPencil_skew _ _ _ z (real_symmetric_matrix_hermitian B hB)
      (real_symmetric_matrix_hermitian A hA) (by simp)
  have hNs : Nᴴ - N = (2 * Complex.I) • diag3 ((z - phi A m).im : ℂ) (m.im : ℂ) := by
    have e1 : ∀ w : ℂ, w - star w = 2 * Complex.I * (w.im : ℂ) := by
      intro w
      have := Complex.sub_conj w
      rw [Complex.star_def, this]
      push_cast; ring
    have e2 : Nᴴ - N = ((L0 B A z : Matrix (Idx p n) (Idx p n) ℂ)ᴴ - L0 B A z) +
        (diag3 (-phi A m) m - diag3 (star (-phi A m)) (star m)) := by
      rw [hN, Matrix.conjTranspose_sub, hd]; abel
    rw [e2, hL, diag3_sub, diag3_eq_proj, diag3_eq_proj, smul_add, smul_smul, smul_smul,
      ← e1 m, ← e1 (z - phi A m), ← add_assoc, ← add_smul]
    congr 2
    simp only [star_sub, star_neg]
    ring
  have key : P - Pᴴ = P * (Nᴴ - N) * Pᴴ := by
    calc P - Pᴴ = P * (Nᴴ * Pᴴ) - (P * N) * Pᴴ := by rw [r3, r2, mul_one, one_mul]
      _ = _ := by simp only [mul_sub, sub_mul, mul_assoc]
  rw [matrixImaginaryPart, key, hNs, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    inv_mul_cancel₀ (by simp), one_smul]

/-- The deterministic equivalent imaginary part has norm at most `40*K^11*Im m`. -/
theorem DetBounds.im_Pi [Nonempty n] (H : DetBounds B A z m K) :
    ‖matrixImaginaryPart (Pimat B A z m)‖ ≤ 40 * K ^ 11 * m.im := by
  have h0 := H.one_le
  have hm := H.solves.1
  have hw := im_sub_phi_pos H.symm_A H.im_z hm
  have hP := H.norm_Pi
  have hh := H.im_h_le
  have hd : ‖(diag3 ((z - phi A m).im : ℂ) (m.im : ℂ) : Matrix (Idx p n) (Idx p n) ℂ)‖ ≤
      10 * K ^ 5 * m.im := by
    rw [diag3_eq_proj]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hw.le,
      Real.norm_of_nonneg hm.le]
    have h1 := mul_le_mul_of_nonneg_left (norm_P1_le (p := p) (n := n)) hw.le
    have h2 := mul_le_mul_of_nonneg_left (norm_P2_le (p := p) (n := n)) hm.le
    have h3 : 1 ≤ K ^ 5 := one_le_pow₀ h0
    nlinarith
  rw [im_Pi_eq H.symm_B H.symm_A H.im_z H.solves]
  have hPs : ‖(Pimat B A z m)ᴴ‖ ≤ 2 * K ^ 3 := by rwa [Matrix.l2_opNorm_conjTranspose]
  calc _ ≤ ‖Pimat B A z m * diag3 ((z - phi A m).im : ℂ) (m.im : ℂ)‖ * ‖(Pimat B A z m)ᴴ‖ :=
        Matrix.l2_opNorm_mul _ _
    _ ≤ (2 * K ^ 3 * (10 * K ^ 5 * m.im)) * (2 * K ^ 3) := by
        refine mul_le_mul ((Matrix.l2_opNorm_mul _ _).trans ?_) hPs (norm_nonneg _) (by positivity)
        exact mul_le_mul hP hd (norm_nonneg _) (by positivity)
    _ = _ := by ring

end Det

/-! ### Model assumptions at the deterministic scalar solution -/

/-- Symmetry, norm and aspect ratio bounds, a bounded upper half-plane domain,
a high-probability noise norm bound, and an initial anisotropic resolvent error bound. -/
structure Model {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    {U : ℕ → Type*} (p : ℕ → ℕ) (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (A : ∀ n, Matrix (Fin n) (Fin n) ℝ) (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ)
    (z : ∀ n, U n → ℂ) (φ : ∀ n, U n → ℝ) (K : ℝ) : Prop where
  one_le : 1 ≤ K
  pos : ∀ n, U n → 1 ≤ n
  symm_B : ∀ n, (B n)ᵀ = B n
  symm_A : ∀ n, (A n)ᵀ = A n
  aspect : ∀ n, (p n : ℝ) ≤ K * n
  aspect_low : ∀ n : ℕ, (n : ℝ) ≤ K * (p n : ℝ)
  norm_A : ∀ n, ‖cx (A n)‖ ≤ K
  norm_B : ∀ n, ‖cx (B n)‖ ≤ K
  im_z : ∀ n u, 0 < (z n u).im
  norm_z : ∀ n u, ‖z n u‖ ≤ K
  phi_nonneg : ∀ n u, 0 ≤ φ n u
  norm_M : ∀ n u, ‖Mof (B n) (z n u) (phi (A n) (mdet (B n) (A n) (z n u)))‖ ≤ K
  norm_R : ∀ n u, ‖Rof (A n) (mdet (B n) (A n) (z n u))‖ ≤ K
  norm_Z : WHP μ fun n => {ω | ‖(Z n ω).map Complex.ofReal‖ ≤ K}
  close : ODomMat μ (fun n u ω => Jmat (B n) (A n) (z n u) (Z n ω) -
    Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u))) (fun n u _ => φ n u)

section ModelLink
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {U : ℕ → Type*} {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {z : ∀ n, U n → ℂ} {φ : ∀ n, U n → ℝ} {K : ℝ}

theorem Model.nonempty (H : Model μ p B A Z z φ K) {n : ℕ} (u : U n) :
    Nonempty (Fin n) ∧ Nonempty (Fin (p n)) := by
  have h1 := H.pos n u
  have h2 := H.aspect_low n
  have h3 : p n ≠ 0 := by
    intro h
    rw [h, Nat.cast_zero, mul_zero] at h2
    have h4 : (1 : ℝ) ≤ n := by exact_mod_cast h1
    linarith
  exact ⟨⟨⟨0, h1⟩⟩, ⟨⟨0, Nat.pos_of_ne_zero h3⟩⟩⟩

theorem Model.detBounds (H : Model μ p B A Z z φ K) (n : ℕ) (u : U n) :
    DetBounds (B n) (A n) (z n u) (mdet (B n) (A n) (z n u)) K := by
  obtain ⟨h1, h2⟩ := H.nonempty u
  refine ⟨H.one_le, H.symm_B n, H.symm_A n, H.im_z n u,
    mdet_spec (H.symm_B n) (H.symm_A n) (H.im_z n u), ?_, ?_, H.norm_A n, H.norm_B n,
    H.norm_z n u, H.norm_M n u, H.norm_R n u⟩
  · simpa using H.aspect n
  · simpa using H.aspect_low n

/-- The model assumptions give the resolvent estimate assumptions at the deterministic
scalar solution, with constant `40*K^11`. -/
theorem Model.standing [∀ n, IsProbabilityMeasure (μ n)] (H : Model μ p B A Z z φ K) :
    Standing μ p B A Z z (fun n u => Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u)))
      (fun n u => (mdet (B n) (A n) (z n u)).im) φ (40 * K ^ 11) := by
  have h0 := H.one_le
  have k1 : K ≤ 40 * K ^ 11 := by
    have : K ≤ K ^ 11 := le_self_pow₀ h0 (by norm_num)
    linarith [pow_nonneg (by linarith : (0 : ℝ) ≤ K) 11]
  have k3 : 2 * K ^ 3 ≤ 40 * K ^ 11 := by
    have h1 : K ^ 3 ≤ K ^ 11 := pow_le_pow_right₀ h0 (by norm_num)
    have h2 : 0 ≤ K ^ 11 := by positivity
    linarith
  have k5 : 9 * K ^ 5 ≤ 40 * K ^ 11 := by
    have h1 : K ^ 5 ≤ K ^ 11 := pow_le_pow_right₀ h0 (by norm_num)
    have h2 : 0 ≤ K ^ 11 := by positivity
    linarith
  refine ⟨h0.trans k1, H.symm_B, H.symm_A, H.im_z, fun n => ?_, fun n => (H.norm_A n).trans k1,
    H.phi_nonneg, fun n u => ?_, fun n u => ?_, fun n u => ?_, fun D hD => ?_, H.close⟩
  · exact (H.aspect n).trans (mul_le_mul_of_nonneg_right k1 (Nat.cast_nonneg n))
  · have := (H.nonempty u).1
    have hd := H.detBounds n u
    exact (hd.eta_le_im_h.trans hd.im_h_le).trans
      (mul_le_mul_of_nonneg_right k5 hd.solves.1.le)
  · have := (H.nonempty u).1
    exact (H.detBounds n u).norm_Pi.trans k3
  · have := (H.nonempty u).1
    exact (H.detBounds n u).im_Pi
  · filter_upwards [H.norm_Z D hD] with n hn
    exact (measureReal_mono (Set.compl_subset_compl.mpr fun ω hω => le_trans hω k1)
      (measure_ne_top _ _)).trans hn

end ModelLink

end AnisotropicLocalLaws
