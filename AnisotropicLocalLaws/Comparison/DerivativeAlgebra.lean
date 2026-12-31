import AnisotropicLocalLaws.Fluctuation.UpsilonDerivative

/-! # Imaginary parts of resolvent words and Ward bounds

`im_word_eq_sum` expands the imaginary part of a word with Hermitian perturbation factors.
`col_I1_energy` and `row_I1_energy` give physical block Ward energies.
`norm_J_P1_J_le` bounds a projected product of resolvents from two matrices.
-/


open Finset
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

/-! ### Imaginary parts of words -/

section Alg
variable {ι : Type*} [Fintype ι]

/-- `Im (J D W) = J D (Im W) + (Im J) D W*` for a Hermitian `D` with `W* D J* = J* D W*`. -/
theorem im_mul_herm (J D W : Matrix ι ι ℂ) (hW : Wᴴ * D * Jᴴ = Jᴴ * D * Wᴴ) (hD : Dᴴ = D) :
    matrixImaginaryPart (J * D * W) =
      J * D * matrixImaginaryPart W + matrixImaginaryPart J * (D * Wᴴ) := by
  have e : (J * D * W)ᴴ = Jᴴ * D * Wᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hD, ← hW, mul_assoc]
  unfold matrixImaginaryPart
  rw [e, Matrix.mul_smul, Matrix.smul_mul, ← smul_add]
  congr 1
  simp only [mul_sub, sub_mul, mul_assoc]
  abel

variable [DecidableEq ι]

theorem conjTranspose_word (J D : Matrix ι ι ℂ) (hD : Dᴴ = D) (k : ℕ) :
    (J * (D * J) ^ k)ᴴ = Jᴴ * (D * Jᴴ) ^ k := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_pow, Matrix.conjTranspose_mul, hD]
  induction k with
  | zero => simp
  | succ k ih =>
    calc (Jᴴ * D) ^ (k + 1) * Jᴴ = ((Jᴴ * D) ^ k * Jᴴ) * (D * Jᴴ) := by
          rw [pow_succ]; simp only [mul_assoc]
      _ = _ := by rw [ih, mul_assoc, ← pow_succ]

/-- For Hermitian `D`, the imaginary part of `J*(D*J)^k` is a sum with one imaginary-part factor. -/
theorem im_word_eq_sum (J D : Matrix ι ι ℂ) (hD : Dᴴ = D) (k : ℕ) :
    matrixImaginaryPart (J * (D * J) ^ k) =
      ∑ j ∈ range (k + 1), (J * D) ^ j * matrixImaginaryPart J * (D * Jᴴ) ^ (k - j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hw := conjTranspose_word J D hD k
    have e : J * (D * J) ^ (k + 1) = J * D * (J * (D * J) ^ k) := by
      rw [pow_succ']; simp only [mul_assoc]
    have h1 : D * (Jᴴ * (D * Jᴴ) ^ k) = (D * Jᴴ) ^ (k + 1) := by
      rw [pow_succ', mul_assoc]
    have h2 : Jᴴ * (D * Jᴴ) ^ k * D * Jᴴ = Jᴴ * D * (Jᴴ * (D * Jᴴ) ^ k) := by
      rw [mul_assoc Jᴴ D, h1, pow_succ]; simp only [mul_assoc]
    rw [e, im_mul_herm J D _ (by rw [hw]; exact h2) hD, ih, hw, h1, sum_range_succ' _ (k + 1),
      mul_sum]
    congr 1
    · refine sum_congr rfl fun j _ => ?_
      rw [pow_succ', Nat.add_sub_add_right]; simp only [mul_assoc]
    · simp

omit [Fintype ι] [DecidableEq ι] in
theorem imPart_diag (J : Matrix ι ι ℂ) (a : ι) :
    matrixImaginaryPart J a a = ((J a a).im : ℂ) := by
  simp only [matrixImaginaryPart, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply,
    smul_eq_mul]
  have := Complex.sub_conj (J a a)
  rw [starRingEnd_apply] at this
  rw [this]
  field_simp [Complex.I_ne_zero]
  push_cast; ring

omit [DecidableEq ι] in
/-- Cauchy-Schwarz with square roots. -/
theorem norm_sum_mul_le_sqrt (x y : ι → ℂ) :
    ‖∑ i, x i * y i‖ ≤ √(∑ i, ‖x i‖ ^ 2) * √(∑ i, ‖y i‖ ^ 2) := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

end Alg

/-! ### Projected Ward bounds -/

section Ward
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]

omit [Fintype p] [Fintype n] in
theorem Dmat_conjTranspose (μ : n) (i : p) :
    (Dmat μ i : Matrix (Idx p n) (Idx p n) ℂ)ᴴ = Dmat μ i := by
  simp [realEntryPerturbation, Matrix.conjTranspose_add, Matrix.conjTranspose_single, add_comm]

omit [DecidableEq n] in
/-- `(M P₁ N)_{ac} = ∑_{j ∈ I₁} M_{aj} N_{jc}`. -/
theorem mul_P1_mul_apply (M N : Matrix (Idx p n) (Idx p n) ℂ) (a c : Idx p n) :
    (M * P1 * N : Matrix (Idx p n) (Idx p n) ℂ) a c = ∑ j : p, M a (lab1 j) * N (lab1 j) c := by
  simp [Matrix.mul_apply, P1, Fintype.sum_sum_type, Matrix.one_apply]

variable {B : Matrix p p ℝ} {A : Matrix n n ℝ} {z : ℂ}

/-- `∑_{j ∈ I₁} |J_{jc}|² = Im J_{cc} / η`. -/
theorem col_I1_energy (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ)
    (c : Idx p n) :
    ∑ j : p, ‖Jmat B A z Z (lab1 j) c‖ ^ 2 = (Jmat B A z Z c c).im / z.im := by
  have h := ward_I1 hB hA hz Z (Pi.single c 1)
  have e : rv (Pi.single c (1 : ℝ)) = (Pi.single c 1 : Idx p n → ℂ) := by
    ext a; by_cases hac : a = c
    · subst hac; simp [rv]
    · simp [rv, hac]
  rw [e, ← entry_form, Matrix.mulVec_single_one] at h
  exact h

/-- `∑_{j ∈ I₁} |J_{aj}|² = Im J_{aa} / η`. -/
theorem row_I1_energy (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ)
    (a : Idx p n) :
    ∑ j : p, ‖Jmat B A z Z a (lab1 j)‖ ^ 2 = (Jmat B A z Z a a).im / z.im := by
  rw [← col_I1_energy hB hA hz Z a]
  refine sum_congr rfl fun j _ => ?_
  rw [← congrFun (congrFun (J_symm hB hA hz Z) a) (lab1 j), Matrix.transpose_apply]

/-- `v_a = Im J_{aa} ≥ 0`. -/
theorem im_J_diag_nonneg (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ)
    (a : Idx p n) : 0 ≤ (Jmat B A z Z a a).im := by
  have h := row_I1_energy hB hA hz Z a
  have h0 : 0 ≤ (Jmat B A z Z a a).im / z.im := h ▸ sum_nonneg fun _ _ => sq_nonneg _
  simpa [hz.ne'] using mul_nonneg h0 hz.le

theorem sqrt_div_mul_sqrt_div {u v η : ℝ} (hu : 0 ≤ u) (hη : 0 < η) :
    √(u / η) * √(v / η) = √(u * v) / η := by
  rw [← Real.sqrt_mul (div_nonneg hu hη.le), div_mul_div_comm,
    Real.sqrt_div' _ (mul_self_nonneg η), Real.sqrt_mul_self hη.le]

/-- The projected product of two resolvents is bounded by the geometric mean of their
diagonal imaginary parts divided by the height. -/
theorem norm_J_P1_J_le (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z Z' : Matrix n p ℝ)
    (a c : Idx p n) :
    ‖(Jmat B A z Z * P1 * Jmat B A z Z' : Matrix (Idx p n) (Idx p n) ℂ) a c‖ ≤
      √((Jmat B A z Z a a).im * (Jmat B A z Z' c c).im) / z.im := by
  rw [mul_P1_mul_apply, ← sqrt_div_mul_sqrt_div (im_J_diag_nonneg hB hA hz Z a) hz,
    ← row_I1_energy hB hA hz Z a, ← col_I1_energy hB hA hz Z' c]
  exact norm_sum_mul_le_sqrt _ _

/-- Each entry of the matrix imaginary part is bounded by the geometric mean of
the corresponding diagonal imaginary parts. -/
theorem norm_imPart_J_le (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ)
    (a c : Idx p n) :
    ‖matrixImaginaryPart (Jmat B A z Z) a c‖ ≤
      √((Jmat B A z Z a a).im * (Jmat B A z Z c c).im) := by
  have h : ‖(Jmat B A z Z * P1 * (Jmat B A z Z)ᴴ : Matrix (Idx p n) (Idx p n) ℂ) a c‖ ≤
      √((Jmat B A z Z a a).im * (Jmat B A z Z c c).im) / z.im := by
    rw [mul_P1_mul_apply, ← sqrt_div_mul_sqrt_div (im_J_diag_nonneg hB hA hz Z a) hz,
      ← row_I1_energy hB hA hz Z a, ← row_I1_energy hB hA hz Z c]
    refine (norm_sum_mul_le_sqrt _ _).trans (le_of_eq ?_)
    simp only [Matrix.conjTranspose_apply, norm_star]
  rw [(ward_identity hB hA hz Z).1, Matrix.smul_apply, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg hz.le]
  calc _ ≤ z.im * (√((Jmat B A z Z a a).im * (Jmat B A z Z c c).im) / z.im) :=
        mul_le_mul_of_nonneg_left h hz.le
    _ = _ := by field_simp

theorem sqrt_mul_le_of_le {u v M : ℝ} (hv : 0 ≤ v) (hM : 0 ≤ M) (h1 : u ≤ M) (h2 : v ≤ M) :
    √(u * v) ≤ M := by
  rw [← Real.sqrt_mul_self hM]
  exact Real.sqrt_le_sqrt (mul_le_mul h1 h2 hv hM)

end Ward

end AnisotropicLocalLaws
