import AnisotropicLocalLaws.Fluctuation.TruncatedEntries

/-! # Deterministic bounds and grids for scalar residuals

`emb1` and `emb2` embed weights into the two active diagonal blocks.
`inv_perturb` bounds the inverse and inverse difference under a small perturbation.
`ground_spec` approximates bounded complex parameters by a polynomial-size grid.
-/


open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

/-! ### Block weights -/

section Blocks
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]

/-- A `p × p` matrix in the `[11]` block. -/
def emb1 (M : Matrix p p ℂ) : Matrix (Idx p n) (Idx p n) ℂ := Matrix.fromBlocks M 0 0 0

/-- An `n × n` matrix in the `[22]` block. -/
def emb2 (N : Matrix n n ℂ) : Matrix (Idx p n) (Idx p n) ℂ :=
  Matrix.fromBlocks 0 0 0 (Matrix.fromBlocks N 0 0 0)

theorem norm_emb1_le (M : Matrix p p ℂ) : ‖(emb1 M : Matrix (Idx p n) (Idx p n) ℂ)‖ ≤ ‖M‖ :=
  blockDiagonal_norm_le _ _ _ (norm_nonneg _) le_rfl (by simp)

theorem norm_emb2_le (N : Matrix n n ℂ) : ‖(emb2 N : Matrix (Idx p n) (Idx p n) ℂ)‖ ≤ ‖N‖ :=
  blockDiagonal_norm_le _ _ _ (norm_nonneg _) (by simp)
    (blockDiagonal_norm_le _ _ _ (norm_nonneg _) le_rfl (by simp))

omit [DecidableEq p] [DecidableEq n] in
theorem trace_emb1_mul (M : Matrix p p ℂ) (U : Matrix (Idx p n) (Idx p n) ℂ) :
    Matrix.trace (emb1 M * U) = Matrix.trace (M * blk11 U) := by
  simp [emb1, Matrix.trace, Matrix.mul_apply, Fintype.sum_sum_type]

omit [DecidableEq p] [DecidableEq n] in
theorem trace_emb2_mul (N : Matrix n n ℂ) (U : Matrix (Idx p n) (Idx p n) ℂ) :
    Matrix.trace (emb2 N * U) = Matrix.trace (N * blk22 U) := by
  simp [emb2, Matrix.trace, Matrix.mul_apply, Fintype.sum_sum_type]

end Blocks

/-! ### Inverse perturbations -/

section Perturb
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem vectorEnergy_eq_zero {v : ι → ℂ} (h : vectorEnergy v = 0) : v = 0 := by
  funext i
  have h1 : ‖v i‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h i (Finset.mem_univ i)
  simpa using h1

/-- If `‖X⁻¹‖ ≤ K` and `‖E‖ ≤ 1/(2K)`, then `X + E` is invertible, with
`‖(X+E)⁻¹‖ ≤ 2K` and `‖(X+E)⁻¹ - X⁻¹‖ ≤ 2K²‖E‖`. -/
theorem inv_perturb {X E : Matrix ι ι ℂ} (hX : IsUnit X) {K : ℝ} (hK : 0 < K)
    (hXK : ‖X⁻¹‖ ≤ K) (hE : ‖E‖ ≤ 1 / (2 * K)) :
    IsUnit (X + E) ∧ ‖(X + E)⁻¹‖ ≤ 2 * K ∧ ‖(X + E)⁻¹ - X⁻¹‖ ≤ 2 * K ^ 2 * ‖E‖ := by
  have hXd : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det _).mp hX
  have hXX : X⁻¹ * X = 1 := Matrix.nonsing_inv_mul _ hXd
  have hT : ‖X⁻¹ * E‖ ≤ 1 / 2 := by
    calc ‖X⁻¹ * E‖ ≤ ‖X⁻¹‖ * ‖E‖ := norm_mul_le _ _
      _ ≤ K * (1 / (2 * K)) := mul_le_mul hXK hE (norm_nonneg _) hK.le
      _ = 1 / 2 := by field_simp
  have hU : IsUnit (X + E) := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro v w hvw
    have hd : (X + E) *ᵥ (v - w) = 0 := by
      rw [Matrix.mulVec_sub, hvw, sub_self]
    have hd2 : v - w = -((X⁻¹ * E) *ᵥ (v - w)) := by
      have h1 : X⁻¹ *ᵥ ((X + E) *ᵥ (v - w)) = 0 := by rw [hd, Matrix.mulVec_zero]
      rw [Matrix.mulVec_mulVec, Matrix.mul_add, hXX, Matrix.add_mulVec, Matrix.one_mulVec] at h1
      rw [← Matrix.mulVec_mulVec] at h1 ⊢
      exact eq_neg_of_add_eq_zero_left h1
    have he := vectorEnergy_mulVec_le (X⁻¹ * E) (v - w) (1 / 2) (by norm_num) hT
    have hneg : vectorEnergy (-((X⁻¹ * E) *ᵥ (v - w))) = vectorEnergy ((X⁻¹ * E) *ᵥ (v - w)) := by
      simp [vectorEnergy]
    rw [← hneg, ← hd2] at he
    have h0 := vectorEnergy_nonneg (v - w)
    have hz : vectorEnergy (v - w) = 0 := by nlinarith
    exact sub_eq_zero.mp (vectorEnergy_eq_zero hz)
  have hNd : IsUnit (X + E).det := (Matrix.isUnit_iff_isUnit_det _).mp hU
  set N := (X + E)⁻¹ with hN
  have hNX : N * (X + E) = 1 := Matrix.nonsing_inv_mul _ hNd
  have key : N = X⁻¹ - N * E * X⁻¹ := by
    have : N * X = 1 - N * E := by
      rw [Matrix.mul_add] at hNX; exact eq_sub_of_add_eq hNX
    calc N = N * X * X⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hXd, Matrix.mul_one]
      _ = X⁻¹ - N * E * X⁻¹ := by rw [this, Matrix.sub_mul, Matrix.one_mul]
  have hNE : ‖N * E * X⁻¹‖ ≤ ‖N‖ * ‖E‖ * K :=
    (norm_mul_le _ _).trans (mul_le_mul (norm_mul_le _ _) hXK (norm_nonneg _)
      (by positivity))
  have hEK : ‖E‖ * K ≤ 1 / 2 := by
    calc ‖E‖ * K ≤ 1 / (2 * K) * K := mul_le_mul_of_nonneg_right hE hK.le
      _ = 1 / 2 := by field_simp
  have hNb : ‖N‖ ≤ 2 * K := by
    have h1 : ‖N‖ ≤ K + ‖N‖ * ‖E‖ * K := by
      calc ‖N‖ = ‖X⁻¹ - N * E * X⁻¹‖ := by rw [← key]
        _ ≤ ‖X⁻¹‖ + ‖N * E * X⁻¹‖ := norm_sub_le _ _
        _ ≤ K + ‖N‖ * ‖E‖ * K := add_le_add hXK hNE
    have h2 : ‖N‖ * ‖E‖ * K ≤ ‖N‖ * (1 / 2) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hEK (norm_nonneg _)
    linarith
  refine ⟨hU, hNb, ?_⟩
  have e : N - X⁻¹ = -(N * E * X⁻¹) := by
    nth_rewrite 1 [key]; abel
  rw [e, norm_neg]
  calc ‖N * E * X⁻¹‖ ≤ ‖N‖ * ‖E‖ * K := hNE
    _ ≤ 2 * K * ‖E‖ * K := by gcongr
    _ = 2 * K ^ 2 * ‖E‖ := by ring

end Perturb

/-! ### A polynomial forcing bound -/

section UpsBound
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
variable {B : Matrix p p ℝ} {A : Matrix n n ℝ} {z : ℂ}

theorem norm_ninv_trace_blk11_le (K : Matrix (Idx p n) (Idx p n) ℂ) :
    ‖ninv n * Matrix.trace (blk11 K)‖ ≤ ‖ninv n‖ * (Fintype.card p * ‖K‖) := by
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => norm_entry_le K (lab1 i) (lab1 i)).trans ?_
  simp

theorem norm_ninv_trace_blk22_le (K : Matrix (Idx p n) (Idx p n) ℂ) :
    ‖ninv n * Matrix.trace (blk22 K)‖ ≤ ‖ninv n‖ * (Fintype.card n * ‖K‖) := by
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => norm_entry_le K (lab2 i) (lab2 i)).trans ?_
  simp

theorem norm_Gamd_le (K : Matrix (Idx p n) (Idx p n) ℂ) :
    ‖Gamd K‖ ≤ ‖ninv n * Matrix.trace (blk22 K)‖ + ‖ninv n * Matrix.trace (blk11 K)‖ := by
  rw [Gamd_eq_diag3, diag3_eq_proj]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left norm_P1_le (norm_nonneg _)).trans (by simp)
  · rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left norm_P2_le (norm_nonneg _)).trans (by simp)

/-- The norm of the forcing is bounded using the noise norm, the two normalized
block trace norms, and the resolvent norm. -/
theorem norm_Ups_le (Z : Matrix n p ℝ) :
    ‖Ups B A z Z‖ ≤ (‖Z.map Complex.ofReal‖ +
      (‖ninv n * Matrix.trace (blk22 (Jmat B A z Z))‖ +
        ‖ninv n * Matrix.trace (blk11 (Jmat B A z Z))‖)) * ‖Jmat B A z Z‖ := by
  rw [Ups, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      (RealNoiseNorm.real_realNoiseMatrix_opNorm_le Z) (norm_nonneg _))
  · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_Gamd_le _) (norm_nonneg _))

end UpsBound

/-! ### A complex parameter grid -/

/-- Half the side of the grid, in mesh units: `n^38`. -/
def gN (n : ℕ) : ℕ := n ^ 38

/-- The mesh scale `n^30`. -/
noncomputable def gsc (n : ℕ) : ℝ := (n : ℝ) ^ 30

/-- The grid labels. -/
abbrev Grid (n : ℕ) := Fin (2 * gN n + 1) × Fin (2 * gN n + 1)

/-- The coordinate of a grid label. -/
noncomputable def gco (n : ℕ) (a : Fin (2 * gN n + 1)) : ℝ :=
  (((a : ℕ) : ℝ) - (gN n : ℝ)) / gsc n

/-- The grid point of a label. -/
noncomputable def gpt (n : ℕ) (w : Grid n) : ℂ := ⟨gco n w.1, gco n w.2⟩

/-- A lower grid index for a real coordinate, clamped to the finite grid range. -/
noncomputable def gidx (n : ℕ) (x : ℝ) : Fin (2 * gN n + 1) :=
  ⟨min (2 * gN n) (Int.toNat (⌊x * gsc n⌋ + gN n)), by omega⟩

/-- A grid index obtained by rounding and clamping both coordinates of a complex number. -/
noncomputable def ground (n : ℕ) (w : ℂ) : Grid n := (gidx n w.re, gidx n w.im)

theorem gsc_pos {n : ℕ} (hn : 1 ≤ n) : 0 < gsc n := by
  unfold gsc; have : (0 : ℝ) < n := by exact_mod_cast hn
  positivity

theorem gidx_spec {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : |x| ≤ (n : ℝ) ^ 8) :
    |gco n (gidx n x) - x| ≤ 1 / gsc n := by
  have hs := gsc_pos hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hxs : |x * gsc n| ≤ (gN n : ℝ) := by
    rw [abs_mul, abs_of_pos hs, gN, gsc]
    push_cast
    calc |x| * (n : ℝ) ^ 30 ≤ (n : ℝ) ^ 8 * (n : ℝ) ^ 30 :=
          mul_le_mul_of_nonneg_right hx (by positivity)
      _ = (n : ℝ) ^ 38 := by ring
  obtain ⟨h1, h2⟩ := abs_le.mp hxs
  set f := ⌊x * gsc n⌋ with hf
  have hf1 : (-(gN n : ℤ)) ≤ f := by
    rw [hf, Int.le_floor]; push_cast; exact h1
  have hf2 : f ≤ (gN n : ℤ) := by
    have : (f : ℝ) ≤ gN n := (Int.floor_le _).trans h2
    exact_mod_cast this
  have ht : ((Int.toNat (f + gN n) : ℕ) : ℤ) = f + gN n := Int.toNat_of_nonneg (by omega)
  have hmin : min (2 * gN n) (Int.toNat (f + gN n)) = Int.toNat (f + gN n) := by
    apply min_eq_right
    have : ((Int.toNat (f + gN n) : ℕ) : ℤ) ≤ 2 * gN n := by rw [ht]; omega
    exact_mod_cast this
  have hval : ((gidx n x : ℕ) : ℝ) - gN n = f := by
    simp only [gidx]
    rw [← hf, hmin]
    have : (((Int.toNat (f + gN n)) : ℕ) : ℝ) = ((f + gN n : ℤ) : ℝ) := by exact_mod_cast ht
    rw [this]; push_cast; ring
  rw [gco, hval]
  have hfl := Int.floor_le (x * gsc n)
  have hlt := Int.lt_floor_add_one (x * gsc n)
  rw [← hf] at hfl hlt
  rw [abs_le]
  constructor
  · have h3 : (x * gsc n - 1) / gsc n ≤ (f : ℝ) / gsc n :=
      div_le_div_of_nonneg_right (by linarith) hs.le
    rw [sub_div, mul_div_cancel_right₀ _ hs.ne'] at h3
    linarith
  · have h3 : (f : ℝ) / gsc n ≤ x * gsc n / gsc n := div_le_div_of_nonneg_right hfl hs.le
    rw [mul_div_cancel_right₀ _ hs.ne'] at h3
    have h4 : 0 ≤ 1 / gsc n := by positivity
    linarith

theorem ground_spec {n : ℕ} (hn : 1 ≤ n) {w : ℂ} (hw : ‖w‖ ≤ (n : ℝ) ^ 8) :
    ‖gpt n (ground n w) - w‖ ≤ 2 / gsc n := by
  have h1 := gidx_spec hn ((Complex.abs_re_le_norm w).trans hw)
  have h2 := gidx_spec hn ((Complex.abs_im_le_norm w).trans hw)
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [gpt, ground, Complex.sub_re, Complex.sub_im]
  calc |gco n (gidx n w.re) - w.re| + |gco n (gidx n w.im) - w.im| ≤ 1 / gsc n + 1 / gsc n :=
        add_le_add h1 h2
    _ = 2 / gsc n := by ring

theorem card_grid_le {n : ℕ} (hn : 2 ≤ n) : (Nat.card (Grid n) : ℝ) ≤ (n : ℝ) ^ (80 : ℝ) := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]
  have e : (n : ℝ) ^ (80 : ℝ) = ((n : ℝ) ^ 40) ^ 2 := by
    rw [← pow_mul]; exact_mod_cast Real.rpow_natCast (n : ℝ) 80
  rw [e]
  push_cast
  have hg : (2 * (gN n : ℝ) + 1) ≤ (n : ℝ) ^ 40 := by
    rw [gN]; push_cast
    have h38 : (1 : ℝ) ≤ (n : ℝ) ^ 38 := one_le_pow₀ (by linarith)
    have : (n : ℝ) ^ 40 = (n : ℝ) ^ 38 * (n : ℝ) ^ 2 := by ring
    rw [this]
    have h4 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 38)]
  have h0 : (0 : ℝ) ≤ 2 * (gN n : ℝ) + 1 := by positivity
  nlinarith

end AnisotropicLocalLaws
