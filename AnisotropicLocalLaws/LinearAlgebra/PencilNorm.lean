import Mathlib.Analysis.Matrix.Hermitian
import AnisotropicLocalLaws.LinearAlgebra.PencilEnergy

/-! # Operator bounds for the linearization factors

`hermitian_shift_inverse_norm` bounds a Hermitian resolvent by the reciprocal height.
`auxiliaryBlockInverse_norm_le` controls the auxiliary inverse without inverting A.
`schurFactorCol_norm_sq_le` bounds the squared norm of the Schur factor.
-/


open scoped Matrix Matrix.Norms.L2Operator BigOperators ComplexInnerProductSpace

namespace AnisotropicLocalLaws

/-- A vectorwise squared-energy bound controls the induced matrix norm. -/
theorem matrix_norm_le_of_energy
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℂ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ v : n → ℂ, vectorEnergy (M *ᵥ v) ≤ C^2 * vectorEnergy v) :
    ‖M‖ ≤ C := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro x
  have he := h x
  rw [vectorEnergy_eq_norm_sq, vectorEnergy_eq_norm_sq] at he
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  simpa [mul_pow, Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.equiv] using he

theorem matrix_identity_norm_le_one
    {n : Type*} [Fintype n] [DecidableEq n] : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
  apply matrix_norm_le_of_energy _ 1 (by norm_num)
  intro v
  simp only [Matrix.one_mulVec, one_pow, one_mul, le_refl]

/-- Complex quadratic Cauchy–Schwarz in the precise Euclidean convention. -/
theorem dotProduct_norm_le_euclidean
    {n : Type*} [Fintype n] (u v : n → ℂ) :
    ‖star u ⬝ᵥ v‖ ≤ ‖(EuclideanSpace.equiv n ℂ).symm u‖ *
      ‖(EuclideanSpace.equiv n ℂ).symm v‖ := by
  simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, EuclideanSpace.equiv] using
    norm_inner_le_norm (𝕜 := ℂ) ((EuclideanSpace.equiv n ℂ).symm u)
      ((EuclideanSpace.equiv n ℂ).symm v)

/-- The unprojected self-pairing is the full coordinate energy. -/
theorem self_dotProduct_energy {n : Type*} [Fintype n] (u : n → ℂ) :
    star u ⬝ᵥ u = (vectorEnergy u : ℂ) := by
  simp [dotProduct, vectorEnergy, Complex.conj_mul']

/-- Coercivity of the physical upper-half-plane shift, without a sign
restriction on its Hermitian real part. -/
theorem hermitian_shift_energy
    {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℂ) (z : ℂ) (hH : H.IsHermitian) (hz : 0 < z.im)
    (u v : n → ℂ) (h : (H - z • 1) *ᵥ u = v) :
    vectorEnergy u ≤ (z.im⁻¹)^2 * vectorEnergy v := by
  have hi := hH.im_star_dotProduct_mulVec_self u
  have hq := congrArg (fun w => (star u ⬝ᵥ w).im) h
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, self_dotProduct_energy] at hq
  simp only [smul_eq_mul, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, zero_add] at hq
  change (star u ⬝ᵥ (H *ᵥ u)).im = 0 at hi
  rw [hi, zero_sub] at hq
  have hcs := dotProduct_norm_le_euclidean u v
  have hab := Complex.abs_im_le_norm (star u ⬝ᵥ v)
  have hlo : z.im * vectorEnergy u ≤
      ‖(EuclideanSpace.equiv n ℂ).symm u‖ * ‖(EuclideanSpace.equiv n ℂ).symm v‖ := by
    calc
      _ = |(star u ⬝ᵥ v).im| := by rw [← hq, abs_neg, abs_of_nonneg (mul_nonneg hz.le (vectorEnergy_nonneg u))]
      _ ≤ _ := hab.trans hcs
  rw [vectorEnergy_eq_norm_sq] at hlo
  have hnu := norm_nonneg ((EuclideanSpace.equiv n ℂ).symm u)
  have hnv := norm_nonneg ((EuclideanSpace.equiv n ℂ).symm v)
  have hu : ‖(EuclideanSpace.equiv n ℂ).symm u‖ ≤
      z.im⁻¹ * ‖(EuclideanSpace.equiv n ℂ).symm v‖ := by
    by_cases he : ‖(EuclideanSpace.equiv n ℂ).symm u‖ = 0
    · rw [he]; positivity
    · have hup : 0 < ‖(EuclideanSpace.equiv n ℂ).symm u‖ := lt_of_le_of_ne hnu (Ne.symm he)
      have hb : z.im * ‖(EuclideanSpace.equiv n ℂ).symm u‖ ≤
          ‖(EuclideanSpace.equiv n ℂ).symm v‖ := by nlinarith
      rw [mul_comm z.im⁻¹, ← div_eq_mul_inv]
      apply (le_div_iff₀ hz).mpr
      nlinarith
  rw [vectorEnergy_eq_norm_sq, vectorEnergy_eq_norm_sq]
  have hn : 0 ≤ z.im⁻¹ * ‖(EuclideanSpace.equiv n ℂ).symm v‖ := by positivity
  nlinarith

/-- The Hermitian resolvent has norm at most 1/eta. -/
theorem hermitian_shift_inverse_norm
    {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℂ) (z : ℂ) (hH : H.IsHermitian) (hz : 0 < z.im) :
    ‖(H - z • 1)⁻¹‖ ≤ z.im⁻¹ := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp (hermitian_upper_shift_isUnit H z hH hz)
  apply matrix_norm_le_of_energy _ _ (inv_nonneg.mpr hz.le)
  intro v
  apply hermitian_shift_energy H z hH hz _ v
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hd, Matrix.one_mulVec]

/-- Block diagonal assembly preserves a common induced operator bound. -/
theorem blockDiagonal_norm_le
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) (D : Matrix n n ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hA : ‖A‖ ≤ C) (hD : ‖D‖ ≤ C) :
    ‖Matrix.fromBlocks A (0 : Matrix m n ℂ) 0 D‖ ≤ C := by
  apply matrix_norm_le_of_energy _ C hC
  intro v
  have ha := vectorEnergy_mulVec_le A (v ∘ Sum.inl) C hC hA
  have hd := vectorEnergy_mulVec_le D (v ∘ Sum.inr) C hC hD
  have he : vectorEnergy (Matrix.fromBlocks A (0 : Matrix m n ℂ) 0 D *ᵥ v) =
      vectorEnergy (A *ᵥ (v ∘ Sum.inl)) + vectorEnergy (D *ᵥ (v ∘ Sum.inr)) := by
    simp [vectorEnergy, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  rw [he, vectorEnergy_sum v, mul_add]
  exact add_le_add ha hd

/-- The auxiliary off-diagonal identity swaps two Euclidean blocks isometrically. -/
theorem auxiliary_swap_norm_le_one
    {n : Type*} [Fintype n] [DecidableEq n] :
    ‖Matrix.fromBlocks (0 : Matrix n n ℂ) (1 : Matrix n n ℂ) (1 : Matrix n n ℂ) 0‖ ≤ 1 := by
  apply matrix_norm_le_of_energy _ 1 (by norm_num)
  intro v
  simp [vectorEnergy, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Matrix.one_apply, add_comm]

/-- The singular-safe auxiliary inverse has norm at most 1 + norm A. -/
theorem auxiliaryBlockInverse_norm_le
    {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    ‖auxiliaryBlockInverse A‖ ≤ 1 + ‖A‖ := by
  have he : auxiliaryBlockInverse A =
      Matrix.fromBlocks (0 : Matrix n n ℂ) 1 1 0 + Matrix.fromBlocks (-A) 0 0 0 := by
    simp [auxiliaryBlockInverse, Matrix.fromBlocks_add]
  rw [he]
  apply (norm_add_le _ _).trans
  apply add_le_add auxiliary_swap_norm_le_one
  apply blockDiagonal_norm_le (-A) (0 : Matrix n n ℂ) ‖A‖ (norm_nonneg _)
  · simp
  · simp

/-- Adjoint transport for a rectangular block column. -/
theorem colPair_adjoint
    {p m n : Type*} (U : Matrix m p ℂ) (V : Matrix n p ℂ) :
    (colPair U V)ᴴ = rowPair Uᴴ Vᴴ := by
  ext i (j | j) <;> rfl

/-- The Schur factor Gram matrix, before taking any norm. -/
theorem schurFactorCol_gram
    {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
    (A : Matrix n n ℂ) (X : Matrix n p ℂ) :
    (schurFactorCol A X)ᴴ * schurFactorCol A X =
      1 + Xᴴ * (Aᴴ * A + 1) * X := by
  simp [schurFactorCol, colPair_adjoint, rowPair_mul_colPair,
    Matrix.conjTranspose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]

/-- Exact dimension-free Schur-factor squared-norm bound. -/
theorem schurFactorCol_norm_sq_le
    {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
    (A : Matrix n n ℂ) (X : Matrix n p ℂ) :
    ‖schurFactorCol A X‖^2 ≤ 1 + (1 + ‖A‖^2) * ‖X‖^2 := by
  have hmid : ‖Aᴴ * A + 1‖ ≤ ‖A‖^2 + 1 := by
    calc
      _ ≤ ‖Aᴴ * A‖ + ‖(1 : Matrix n n ℂ)‖ := norm_add_le _ _
      _ ≤ ‖A‖^2 + 1 := by
        rw [Matrix.l2_opNorm_conjTranspose_mul_self, pow_two]
        exact add_le_add (le_refl _) (matrix_identity_norm_le_one (n := n))
  have hprod : ‖Xᴴ * (Aᴴ * A + 1) * X‖ ≤ ‖X‖ * (‖A‖^2 + 1) * ‖X‖ := by
    calc
      _ ≤ ‖Xᴴ * (Aᴴ * A + 1)‖ * ‖X‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖Xᴴ‖ * ‖Aᴴ * A + 1‖) * ‖X‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ ‖X‖ * (‖A‖^2 + 1) * ‖X‖ := by
        rw [Matrix.l2_opNorm_conjTranspose]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hmid (norm_nonneg _)) (norm_nonneg _)
  calc
    _ = ‖(schurFactorCol A X)ᴴ * schurFactorCol A X‖ := by
      rw [Matrix.l2_opNorm_conjTranspose_mul_self, pow_two]
    _ = ‖1 + Xᴴ * (Aᴴ * A + 1) * X‖ := by rw [schurFactorCol_gram]
    _ ≤ ‖(1 : Matrix p p ℂ)‖ + ‖Xᴴ * (Aᴴ * A + 1) * X‖ := norm_add_le _ _
    _ ≤ 1 + ‖X‖ * (‖A‖^2 + 1) * ‖X‖ := add_le_add (matrix_identity_norm_le_one (n := p)) hprod
    _ = _ := by ring

/-- The right Schur factor is the adjoint under the primitive real-entry
and Hermitian hypotheses, so its operator norm is the same. -/
theorem schurFactorRow_eq_adjoint
    {p n : Type*} [Fintype n] [DecidableEq p]
    (A : Matrix n n ℂ) (X : Matrix n p ℂ) (hA : Aᴴ = A) (hX : Xᴴ = Xᵀ) :
    schurFactorRow A X = (schurFactorCol A X)ᴴ := by
  simp [schurFactorRow, schurFactorCol, colPair_adjoint, Matrix.conjTranspose_mul, hA, hX]

end AnisotropicLocalLaws
