import AnisotropicLocalLaws.LinearAlgebra.ProjectedDiagonal
import AnisotropicLocalLaws.Resolvent.Identities

/-! # The deterministic and perturbed Dyson equations

`Pi_MDE` shows that the deterministic equivalent solves the matrix Dyson equation.
`perturbed_equation` expresses the random resolvent equation with its forcing term.
`perturbed_dyson_ii` and `perturbed_dyson_iii` express scalar residuals and resolvent errors.
-/


open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]

/-- A real matrix seen as a complex one. -/
abbrev cx {k l : Type*} (M : Matrix k l ℝ) : Matrix k l ℂ := M.map Complex.ofReal

/-- `R(u) = (I + uA)⁻¹`. -/
noncomputable def Rof (A : Matrix n n ℝ) (u : ℂ) : Matrix n n ℂ := (1 + u • cx A)⁻¹

/-- `φ(u) = n⁻¹ Tr(A (I + uA)⁻¹)`. -/
noncomputable def phi (A : Matrix n n ℝ) (u : ℂ) : ℂ := ninv n * Matrix.trace (cx A * Rof A u)

/-- `(B + (q - z) I)⁻¹`. -/
noncomputable def Mof (B : Matrix p p ℝ) (z q : ℂ) : Matrix p p ℂ := (cx B + (q - z) • 1)⁻¹

/-- A positive-imaginary scalar fixed point of the normalized physical trace map. -/
def SolvesDyson (B : Matrix p p ℝ) (A : Matrix n n ℝ) (z m : ℂ) : Prop :=
  0 < m.im ∧ m = ninv n * Matrix.trace (Mof B z (phi A m))

/-- The block diagonal proxy with independent scalar parameters `m` and `q`. -/
noncomputable def PiOf (B : Matrix p p ℝ) (A : Matrix n n ℝ) (z m q : ℂ) :
    Matrix (Idx p n) (Idx p n) ℂ :=
  Matrix.fromBlocks (Mof B z q) 0 0
    (Matrix.fromBlocks (-(cx A * Rof A m)) (Rof A m) (Rof A m) (m • Rof A m))

/-- `Γ_d`. -/
noncomputable def Gamd (K : Matrix (Idx p n) (Idx p n) ℂ) : Matrix (Idx p n) (Idx p n) ℂ :=
  ninv n • traceChannels K

/-- `Γ_o`. -/
noncomputable def Gamo (K : Matrix (Idx p n) (Idx p n) ℂ) : Matrix (Idx p n) (Idx p n) ℂ :=
  ninv n • transposeChannels K

/-- `diag(a I_p, b I_n, 0)`. -/
def diag3 (a b : ℂ) : Matrix (Idx p n) (Idx p n) ℂ :=
  Matrix.fromBlocks (a • 1) 0 0 (Matrix.fromBlocks (b • 1) 0 0 0)

/-- `K_{[11]}`. -/
abbrev blk11 (K : Matrix (Idx p n) (Idx p n) ℂ) : Matrix p p ℂ := K.submatrix lab1 lab1

/-- `K_{[22]}`. -/
abbrev blk22 (K : Matrix (Idx p n) (Idx p n) ℂ) : Matrix n n ℂ := K.submatrix lab2 lab2

theorem Gam_split (K : Matrix (Idx p n) (Idx p n) ℂ) : Gam K = Gamd K + Gamo K := rfl

theorem Gamd_eq_diag3 (K : Matrix (Idx p n) (Idx p n) ℂ) :
    Gamd K = diag3 (ninv n * Matrix.trace (blk22 K)) (ninv n * Matrix.trace (blk11 K)) := by
  ext (a | a | a) (b | b | b) <;>
    simp [Gamd, diag3, traceChannels, Matrix.diagonal_apply, Matrix.one_apply]

omit [Fintype p] [Fintype n] in
theorem diag3_eq_proj (a b : ℂ) :
    (diag3 a b : Matrix (Idx p n) (Idx p n) ℂ) = a • P1 + b • P2 := by
  simp [diag3, P1, P2, Matrix.fromBlocks_smul, Matrix.fromBlocks_add]

omit [Fintype p] [Fintype n] in
theorem diag3_sub (a b a' b' : ℂ) :
    (diag3 a b : Matrix (Idx p n) (Idx p n) ℂ) - diag3 a' b' = diag3 (a - a') (b - b') := by
  simp only [diag3_eq_proj, sub_smul]
  abel

/-! ### Signs and invertibility -/

theorem isUnit_one_add_smul {A : Matrix n n ℝ} (hA : Aᵀ = A) {u : ℂ} (hu : 0 < u.im) :
    IsUnit (1 + u • cx A) := by
  have hu0 : u ≠ 0 := fun h => by simp [h] at hu
  have him : 0 < (-u⁻¹).im := by
    rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_pos hu (Complex.normSq_pos.mpr hu0)
  have h := hermitian_upper_shift_isUnit (cx A) (-u⁻¹) (real_symmetric_matrix_hermitian A hA) him
  have e : 1 + u • cx A = u • (cx A - (-u⁻¹) • 1) := by
    rw [smul_sub, smul_smul, mul_neg, mul_inv_cancel₀ hu0, neg_smul, one_smul, sub_neg_eq_add,
      add_comm]
  rw [e]
  exact h.smul (Units.mk0 u hu0)

theorem isUnit_shift {B : Matrix p p ℝ} (hB : Bᵀ = B) {z q : ℂ} (h : 0 < (z - q).im) :
    IsUnit (cx B + (q - z) • 1) := by
  have h1 := hermitian_upper_shift_isUnit (cx B) (z - q) (real_symmetric_matrix_hermitian B hB) h
  rwa [sub_eq_add_neg, ← neg_smul, neg_sub] at h1

theorem norm_Mof_le {B : Matrix p p ℝ} (hB : Bᵀ = B) {z q : ℂ} (hz : 0 < z.im)
    (hq : q.im ≤ 0) : ‖Mof B z q‖ ≤ z.im⁻¹ := by
  have h : 0 < (z - q).im := by rw [Complex.sub_im]; linarith
  have h1 := hermitian_shift_inverse_norm (cx B) (z - q) (real_symmetric_matrix_hermitian B hB) h
  rw [sub_eq_add_neg, ← neg_smul, neg_sub] at h1
  refine h1.trans (inv_anti₀ hz ?_)
  rw [Complex.sub_im]
  linarith

/-- `Im φ(u) ≤ 0` when `Im u > 0`. -/
theorem phi_im_nonpos {A : Matrix n n ℝ} (hA : Aᵀ = A) {u : ℂ} (hu : 0 < u.im) :
    (phi A u).im ≤ 0 := by
  have hH : (cx A)ᴴ = cx A := real_symmetric_matrix_hermitian A hA
  have hU := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_add_smul hA hu)
  set R := Rof A u with hR
  have r1 : (1 + u • cx A) * R = 1 := Matrix.mul_nonsing_inv _ hU
  have r2 : R * (1 + u • cx A) = 1 := Matrix.nonsing_inv_mul _ hU
  have hstar : (1 + u • cx A)ᴴ = 1 + star u • cx A := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hH]
  have r3 : (1 + star u • cx A) * Rᴴ = 1 := by
    rw [← hstar, ← Matrix.conjTranspose_mul, r2, Matrix.conjTranspose_one]
  have key : R * cx A - cx A * Rᴴ = (star u - u) • ((R * cx A) * (R * cx A)ᴴ) := by
    have e1 : R * cx A = R * (cx A * (1 + star u • cx A)) * Rᴴ := by
      simp only [mul_assoc, r3, mul_one]
    have e2 : cx A * Rᴴ = R * ((1 + u • cx A) * cx A) * Rᴴ := by
      rw [← mul_assoc, r2, one_mul]
    calc R * cx A - cx A * Rᴴ
        = R * (cx A * (1 + star u • cx A) - (1 + u • cx A) * cx A) * Rᴴ := by
          rw [mul_sub, sub_mul, ← e1, ← e2]
      _ = _ := by
          rw [Matrix.conjTranspose_mul, hH, mul_add, add_mul, mul_one, one_mul,
            add_sub_add_left_eq_sub, Matrix.mul_smul, Matrix.smul_mul, ← sub_smul,
            Matrix.mul_smul, Matrix.smul_mul]
          simp only [mul_assoc]
  have ht := congrArg Matrix.trace key
  have hc : Matrix.trace (cx A * Rᴴ) = star (Matrix.trace (R * cx A)) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hH]
  have hs : Matrix.trace ((R * cx A) * (R * cx A)ᴴ) =
      ((∑ a, ∑ b, ‖(R * cx A) a b‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply (M := R * cx A),
      Matrix.conjTranspose_apply]
    push_cast
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    exact Complex.mul_conj' _
  rw [Matrix.trace_sub, hc, Matrix.trace_smul, hs] at ht
  have him := congrArg Complex.im ht
  have hnn : (0:ℝ) ≤ ∑ a, ∑ b, ‖(R * cx A) a b‖ ^ 2 := by positivity
  have htr : (Matrix.trace (R * cx A)).im ≤ 0 := by
    simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, smul_eq_mul,
      Complex.im_mul_ofReal] at him
    nlinarith
  have hn : ninv n = (((Fintype.card n : ℝ)⁻¹ : ℝ) : ℂ) := by simp [ninv]
  rw [phi, ← hR, Matrix.trace_mul_comm, hn, Complex.im_ofReal_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) htr

/-! ### The deterministic matrix Dyson equation -/

section
variable (B : Matrix p p ℝ) (A : Matrix n n ℝ) (z : ℂ)

theorem PiOf_eq_blockProxy (m q : ℂ) : PiOf B A z m q = blockProxy (cx B) (cx A) z m (-q) := by
  have h : cx B + (q - z) • 1 = cx B - z • 1 - (-q) • 1 := by
    rw [sub_smul, neg_smul]; abel
  rw [PiOf, blockProxy, auxiliaryProxy, Mof, h]
  simp only [Rof, neg_mul]

omit [Fintype p] in
theorem L0_eq : (L0 B A z : Matrix (Idx p n) (Idx p n) ℂ) = deterministicPencil (cx B) (cx A) z := by
  rw [L0, originalPencil_eq_deterministic_add_noise]
  have : realNoiseMatrix (0 : Matrix n p ℂ) = 0 := by
    ext (a | a | a) (b | b | b) <;> simp [realNoiseMatrix, rowPair, colPair]
  rw [this, add_zero]

variable {B A z}

/-- `(L₀ - diag(-q, m, 0)) Π = I`. -/
theorem L0_sub_mul_PiOf (hB : Bᵀ = B) (hA : Aᵀ = A) {m q : ℂ} (hm : 0 < m.im)
    (hq : 0 < (z - q).im) : (L0 B A z - diag3 (-q) m) * PiOf B A z m q = 1 := by
  have h2 : IsUnit (cx B - z • 1 - (-q) • 1) := by
    have := isUnit_shift hB hq
    rwa [show cx B + (q - z) • 1 = cx B - z • 1 - (-q) • 1 by
      rw [sub_smul, neg_smul]; abel] at this
  rw [PiOf_eq_blockProxy, L0_eq]
  exact blockProxy_right_inverse (cx B) (cx A) z m (-q) (isUnit_one_add_smul hA hm) h2

theorem Gamo_PiOf (m q : ℂ) : Gamo (PiOf B A z m q) = 0 := by
  rw [Gamo, PiOf, transposeChannels_block_diagonal, smul_zero]

theorem Gamd_PiOf (m q : ℂ) :
    Gamd (PiOf B A z m q) = diag3 (-phi A m) (ninv n * Matrix.trace (Mof B z q)) := by
  rw [Gamd_eq_diag3]
  congr 1
  · have : blk22 (PiOf B A z m q) = -(cx A * Rof A m) := rfl
    rw [this, Matrix.trace_neg, phi, mul_neg]

/-- The deterministic equivalent `Π(z)`, with `q = φ(m)`. -/
noncomputable def Pimat (B : Matrix p p ℝ) (A : Matrix n n ℝ) (z m : ℂ) :
    Matrix (Idx p n) (Idx p n) ℂ := PiOf B A z m (phi A m)

theorem im_sub_phi_pos (hA : Aᵀ = A) (hz : 0 < z.im) {m : ℂ} (hm : 0 < m.im) :
    0 < (z - phi A m).im := by
  rw [Complex.sub_im]
  linarith [phi_im_nonpos hA hm]

/-- At a scalar Dyson solution, the transpose covariance vanishes and the proxy
is the inverse of the covariance-corrected deterministic pencil. -/
theorem Pi_MDE (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) {m : ℂ} (h : SolvesDyson B A z m) :
    Gamo (Pimat B A z m) = 0 ∧ Gam (Pimat B A z m) = Gamd (Pimat B A z m) ∧
      Gam (Pimat B A z m) = diag3 (-phi A m) m ∧
      IsUnit (L0 B A z - Gam (Pimat B A z m)) ∧
      Pimat B A z m = (L0 B A z - Gam (Pimat B A z m))⁻¹ := by
  have ho : Gamo (Pimat B A z m) = 0 := Gamo_PiOf m _
  have hs : Gam (Pimat B A z m) = Gamd (Pimat B A z m) := by rw [Gam_split, ho, add_zero]
  have hd : Gam (Pimat B A z m) = diag3 (-phi A m) m := by
    rw [hs, Pimat, Gamd_PiOf, ← h.2]
  have hi : (L0 B A z - Gam (Pimat B A z m)) * Pimat B A z m = 1 := by
    rw [hd]
    exact L0_sub_mul_PiOf hB hA h.1 (im_sub_phi_pos hA hz h.1)
  exact ⟨ho, hs, hd, IsUnit.of_mul_eq_one _ hi, (Matrix.inv_eq_right_inv hi).symm⟩

/-! ### Empirical scalars and forcing -/

variable (B A z)

/-- `m_n = n⁻¹ Tr J_{[11]}`. -/
noncomputable def mn (Z : Matrix n p ℝ) : ℂ := ninv n * Matrix.trace (blk11 (Jmat B A z Z))

/-- `q_n = -n⁻¹ Tr J_{[22]}`. -/
noncomputable def qn (Z : Matrix n p ℝ) : ℂ := -(ninv n * Matrix.trace (blk22 (Jmat B A z Z)))

/-- The forcing `X*J + Gamd[J]*J` using only the trace covariance channels. -/
noncomputable def Ups (Z : Matrix n p ℝ) : Matrix (Idx p n) (Idx p n) ℂ :=
  Xmat Z * Jmat B A z Z + Gamd (Jmat B A z Z) * Jmat B A z Z

/-- The block proxy evaluated at the empirical scalars `mn` and `qn`. -/
noncomputable def Pitilde (Z : Matrix n p ℝ) : Matrix (Idx p n) (Idx p n) ℂ :=
  PiOf B A z (mn B A z Z) (qn B A z Z)

theorem Gamd_J (Z : Matrix n p ℝ) :
    Gamd (Jmat B A z Z) = diag3 (-qn B A z Z) (mn B A z Z) := by
  rw [Gamd_eq_diag3, qn, neg_neg, mn]

/-- `Υ° = Υ + Γ_o[J]J`. -/
theorem Upso_eq (Z : Matrix n p ℝ) :
    Upso B A z Z = Ups B A z Z + Gamo (Jmat B A z Z) * Jmat B A z Z := by
  rw [Upso, Ups, Gam_split, add_mul, add_assoc]

/-- `P₃Υ = 0`: the rows of `Υ` with a label in `I₃` vanish. -/
theorem Ups_row3 (Z : Matrix n p ℝ) (μ : n) (b : Idx p n) :
    Ups B A z Z (Sum.inr (Sum.inr μ)) b = 0 := by
  rw [Ups, Gamd_J, ← add_mul, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  rcases c with c | c | c <;>
    simp [Xmat, realNoiseMatrix, diag3, rowPair, colPair]

variable {B A z}

/-- `L₀ J = I - XJ`. -/
theorem L0_mul_J (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) :
    L0 B A z * Jmat B A z Z = 1 - Xmat Z * Jmat B A z Z := by
  rw [X_mul_J hB hA hz]; abel

/-- `(L₀ - Γ_d[J])J = I - Υ`. -/
theorem perturbed_equation (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) :
    (L0 B A z - Gamd (Jmat B A z Z)) * Jmat B A z Z = 1 - Ups B A z Z := by
  rw [sub_mul, L0_mul_J hB hA hz, Ups]; abel

theorem qn_im_nonpos (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) :
    (qn B A z Z).im ≤ 0 := by
  have hn : ninv n = (((Fintype.card n : ℝ)⁻¹ : ℝ) : ℂ) := by simp [ninv]
  rw [qn, Complex.neg_im, hn, Complex.im_ofReal_mul, Matrix.trace, Complex.im_sum]
  refine neg_nonpos.mpr (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => ?_))
  exact ProjectedDiagonal.projected_diagonal_im_nonneg B A Z z hB hA hz (lab2 i)

/-- `Im m_n > 0`. -/
theorem mn_im_pos [Nonempty p] [Nonempty n] (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im)
    (Z : Matrix n p ℝ) : 0 < (mn B A z Z).im := by
  have hn : ninv n = (((Fintype.card n : ℝ)⁻¹ : ℝ) : ℂ) := by simp [ninv]
  have hnn := ProjectedDiagonal.projected_diagonal_im_nonneg B A Z z hB hA hz
  rw [mn, hn, Complex.im_ofReal_mul, Matrix.trace, Complex.im_sum]
  refine mul_pos (by have := Fintype.card_pos (α := n); positivity) ?_
  obtain ⟨i⟩ := ‹Nonempty p›
  refine Finset.sum_pos' (fun a _ => hnn (lab1 a)) ⟨i, Finset.mem_univ _, ?_⟩
  refine lt_of_le_of_ne (hnn (lab1 i)) fun h0 => ?_
  have hw := ProjectedDiagonal.projected_ward_column_energy B A Z z hB hA hz (lab1 i)
  have h0' : (ProjectedDiagonal.pencilInverse B A Z z (lab1 i) (lab1 i)).im = 0 := h0.symm
  rw [h0', zero_div] at hw
  have hcol : ∀ k : p, Jmat B A z Z (lab1 k) (lab1 i) = 0 := by
    intro k
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => sq_nonneg _)).mp hw k (Finset.mem_univ _)
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)
  have hblock := real_originalPencil_physical_block B A Z z hB hA hz
  have hinv := (physicalShift_inverse_equations (cx B) (cx A) (cx Z) z
    (real_symmetric_matrix_hermitian B hB) (real_symmetric_matrix_hermitian A hA)
    (real_matrix_adjoint_transpose Z) hz).1
  rw [← hblock] at hinv
  have hii := congrFun (congrFun hinv i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at hii
  refine one_ne_zero (hii.symm.trans (Finset.sum_eq_zero fun k _ => ?_))
  have : ((originalPencil (cx B) (cx A) (cx Z) z)⁻¹.submatrix Sum.inl Sum.inl) k i = 0 := hcol k
  rw [this, mul_zero]

/-! ### The perturbed Dyson identities -/

variable [Nonempty p] [Nonempty n]

/-- The empirical scalar parameters give invertible auxiliary and physical shifts,
with both physical inverse norms at most the reciprocal height. -/
theorem tilde_inverses (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) :
    IsUnit (1 + mn B A z Z • cx A) ∧ IsUnit (cx B + (qn B A z Z - z) • 1) ∧
      IsUnit (cx B + (phi A (mn B A z Z) - z) • 1) ∧
      ‖Mof B z (qn B A z Z)‖ ≤ z.im⁻¹ ∧ ‖Mof B z (phi A (mn B A z Z))‖ ≤ z.im⁻¹ := by
  have hm := mn_im_pos hB hA hz Z
  have hq := qn_im_nonpos hB hA hz Z
  refine ⟨isUnit_one_add_smul hA hm, isUnit_shift hB ?_, isUnit_shift hB (im_sub_phi_pos hA hz hm),
    norm_Mof_le hB hz hq, norm_Mof_le hB hz (phi_im_nonpos hA hm)⟩
  rw [Complex.sub_im]; linarith

/-- The random resolvent equals the empirical proxy minus that proxy times the forcing. -/
theorem perturbed_dyson_i (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) :
    Jmat B A z Z = Pitilde B A z Z - Pitilde B A z Z * Ups B A z Z := by
  have hq : 0 < (z - qn B A z Z).im := by
    rw [Complex.sub_im]; linarith [qn_im_nonpos hB hA hz Z]
  have h := mul_eq_one_comm.mp
    (L0_sub_mul_PiOf (B := B) (z := z) hB hA (mn_im_pos hB hA hz Z) hq)
  rw [← Gamd_J] at h
  calc Jmat B A z Z = Pitilde B A z Z * (L0 B A z - Gamd (Jmat B A z Z)) * Jmat B A z Z := by
        rw [Pitilde, h, one_mul]
    _ = _ := by rw [mul_assoc, perturbed_equation hB hA hz, mul_sub, mul_one]

/-- The physical resolvent block equals its empirical proxy minus the weighted physical forcing. -/
theorem perturbed_dyson_i_11 (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) :
    blk11 (Jmat B A z Z) =
      Mof B z (qn B A z Z) - Mof B z (qn B A z Z) * blk11 (Ups B A z Z) := by
  conv_lhs => rw [perturbed_dyson_i hB hA hz Z]
  ext a b
  simp [Pitilde, PiOf, Matrix.mul_apply, Fintype.sum_sum_type]

omit [Nonempty p] [Nonempty n] in
/-- `J_{[11]}` is the resolvent `G = (ZᵀAZ + B - z)⁻¹`. -/
theorem blk11_J_eq_G (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) :
    blk11 (Jmat B A z Z) = (cx B + (cx Z)ᵀ * cx A * cx Z - z • 1)⁻¹ :=
  real_originalPencil_physical_block B A Z z hB hA hz

/-- The first auxiliary block equals `-A*R` plus `A*R` times the corresponding forcing block. -/
theorem perturbed_dyson_i_22 (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) :
    blk22 (Jmat B A z Z) =
      -(cx A * Rof A (mn B A z Z)) + cx A * Rof A (mn B A z Z) * blk22 (Ups B A z Z) := by
  conv_lhs => rw [perturbed_dyson_i hB hA hz Z]
  ext a b
  simp [Pitilde, PiOf, Matrix.mul_apply (N := Ups B A z Z), Matrix.mul_apply (N := blk22 _),
    Fintype.sum_sum_type, Ups_row3]

/-- The scalar fixed-point residual `u` minus the normalized physical trace map at `u`. -/
noncomputable def Resid (B : Matrix p p ℝ) (A : Matrix n n ℝ) (u z : ℂ) : ℂ :=
  u - ninv n * Matrix.trace (Mof B z (phi A u))

/-- The auxiliary scalar residual is the normalized trace of `A*R` times the auxiliary forcing. -/
theorem perturbed_dyson_ii_q (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) :
    phi A (mn B A z Z) - qn B A z Z =
      ninv n * Matrix.trace (cx A * Rof A (mn B A z Z) * blk22 (Ups B A z Z)) := by
  rw [qn, perturbed_dyson_i_22 hB hA hz Z, Matrix.trace_add, Matrix.trace_neg, phi]
  ring

/-- The scalar equation residual is the auxiliary weighted trace times a product
trace, minus the physical weighted forcing trace. -/
theorem perturbed_dyson_ii (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) :
    Resid B A (mn B A z Z) z =
      ninv n * Matrix.trace (cx A * Rof A (mn B A z Z) * blk22 (Ups B A z Z)) *
          (ninv n * Matrix.trace (Mof B z (qn B A z Z) * Mof B z (phi A (mn B A z Z)))) -
        ninv n * Matrix.trace (Mof B z (qn B A z Z) * blk11 (Ups B A z Z)) := by
  obtain ⟨-, u1, u2, -, -⟩ := tilde_inverses hB hA hz Z
  rw [← perturbed_dyson_ii_q hB hA hz Z]
  set m := mn B A z Z
  set q := qn B A z Z
  have hres : Mof B z q - Mof B z (phi A m) =
      (phi A m - q) • (Mof B z q * Mof B z (phi A m)) := by
    have a1 : Mof B z q * (cx B + (q - z) • 1) = 1 :=
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp u1)
    have a2 : (cx B + (phi A m - z) • 1) * Mof B z (phi A m) = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp u2)
    calc Mof B z q - Mof B z (phi A m)
        = Mof B z q * ((cx B + (phi A m - z) • 1) * Mof B z (phi A m)) -
            (Mof B z q * (cx B + (q - z) • 1)) * Mof B z (phi A m) := by rw [a1, a2, mul_one, one_mul]
      _ = Mof B z q * ((cx B + (phi A m - z) • 1) - (cx B + (q - z) • 1)) * Mof B z (phi A m) := by
          simp only [mul_sub, sub_mul, mul_assoc]
      _ = _ := by
          rw [add_sub_add_left_eq_sub, ← sub_smul, sub_sub_sub_cancel_right, Matrix.mul_smul,
            mul_one, Matrix.smul_mul]
  have ht := congrArg Matrix.trace hres
  rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul] at ht
  have hm : m = ninv n * Matrix.trace (Mof B z q) -
      ninv n * Matrix.trace (Mof B z q * blk11 (Ups B A z Z)) := by
    have := congrArg (fun K => ninv n * Matrix.trace K) (perturbed_dyson_i_11 hB hA hz Z)
    simp only [Matrix.trace_sub, mul_sub] at this
    exact this
  rw [Resid]
  linear_combination hm + ninv n * ht

omit [Nonempty p] [Nonempty n] in
/-- The resolvent error is `-Π*Ups` plus two projected resolvent products scaled
by the empirical scalar errors. -/
theorem perturbed_dyson_iii (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ)
    {m : ℂ} (h : SolvesDyson B A z m) :
    Jmat B A z Z - Pimat B A z m = -(Pimat B A z m * Ups B A z Z) +
      (phi A m - qn B A z Z) • (Pimat B A z m * P1 * Jmat B A z Z) +
      (mn B A z Z - m) • (Pimat B A z m * P2 * Jmat B A z Z) := by
  have hi := mul_eq_one_comm.mp
    (L0_sub_mul_PiOf (B := B) (z := z) hB hA h.1 (im_sub_phi_pos hA hz h.1))
  have e : L0 B A z - diag3 (-phi A m) m =
      (L0 B A z - Gamd (Jmat B A z Z)) + diag3 (phi A m - qn B A z Z) (mn B A z Z - m) := by
    rw [Gamd_J, show phi A m - qn B A z Z = -qn B A z Z - -phi A m by ring, ← diag3_sub]
    abel
  have hJ : Jmat B A z Z = Pimat B A z m * (L0 B A z - diag3 (-phi A m) m) * Jmat B A z Z := by
    rw [Pimat, hi, one_mul]
  conv_lhs => rw [hJ]
  rw [e, mul_assoc, add_mul, perturbed_equation hB hA hz, diag3_eq_proj]
  simp only [mul_add, add_mul, mul_sub, mul_one, Matrix.mul_smul, Matrix.smul_mul, mul_assoc]
  abel

end

end AnisotropicLocalLaws
