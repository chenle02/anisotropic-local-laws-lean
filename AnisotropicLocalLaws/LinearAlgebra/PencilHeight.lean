import AnisotropicLocalLaws.LinearAlgebra.ScalarHeight

/-! # Height comparison for quadratic resolvent forms

`weightedForm` is a finite sum of scalar resolvents with real weights.
`weightedForm_height` compares its values at two positive imaginary parts.
`originalPencil_quadratic_height` applies this comparison to the linearized resolvent.
-/

open scoped Matrix Matrix.Norms.L2Operator BigOperators InnerProductSpace
open AnisotropicLocalLaws

namespace AnisotropicLocalLaws

noncomputable def weightedForm {ι : Type*} [Fintype ι]
    (a : ℝ) (d w : ι → ℝ) (eta : ℝ) : ℂ :=
  (a : ℂ) + ∑ i, (w i : ℂ) * ((d i : ℂ) - Complex.I * eta)⁻¹

theorem weightedForm_im {ι : Type*} [Fintype ι]
    (a : ℝ) (d w : ι → ℝ) (eta : ℝ) :
    (weightedForm a d w eta).im = ∑ i, w i * (((d i : ℂ) - Complex.I * eta)⁻¹).im := by
  simp [weightedForm, Complex.im_sum, Complex.mul_im]

theorem weightedForm_difference {ι : Type*} [Fintype ι]
    (a : ℝ) (d w : ι → ℝ) (eta eta0 : ℝ) :
    weightedForm a d w eta - weightedForm a d w eta0 =
      ∑ i, (w i : ℂ) * (((d i : ℂ) - Complex.I * eta)⁻¹ -
        ((d i : ℂ) - Complex.I * eta0)⁻¹) := by
  simp [weightedForm, mul_sub, Finset.sum_sub_distrib]

theorem weightedForm_difference_bound {ι : Type*} [Fintype ι]
    (a : ℝ) (d w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (eta eta0 : ℝ) (he : 0 < eta) (he0 : eta ≤ eta0) :
    ‖weightedForm a d w eta - weightedForm a d w eta0‖ ≤
      ((eta0-eta)/eta) * (weightedForm a d w eta0).im := by
  rw [weightedForm_difference, weightedForm_im, Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw i)]
  have h := mul_le_mul_of_nonneg_left (scalar_inverse_height_difference (d i) eta eta0 he he0) (hw i)
  simpa only [mul_assoc, mul_left_comm, mul_comm] using h

theorem weightedForm_height {ι : Type*} [Fintype ι]
    (a : ℝ) (d w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (eta eta0 : ℝ) (he : 0 < eta) (he0 : eta ≤ eta0) :
    ‖weightedForm a d w eta‖ ≤ (eta0/eta) * ‖weightedForm a d w eta0‖ := by
  have h := weightedForm_difference_bound a d w hw eta eta0 he he0
  have him : (weightedForm a d w eta0).im ≤ ‖weightedForm a d w eta0‖ :=
    (le_abs_self _).trans (Complex.abs_im_le_norm _)
  have hc : 0 ≤ (eta0-eta)/eta := div_nonneg (sub_nonneg.mpr he0) he.le
  calc
    _ ≤ ‖weightedForm a d w eta - weightedForm a d w eta0‖ +
        ‖weightedForm a d w eta0‖ := norm_le_norm_sub_add _ _
    _ ≤ ((eta0-eta)/eta) * ‖weightedForm a d w eta0‖ +
        ‖weightedForm a d w eta0‖ := add_le_add (h.trans (mul_le_mul_of_nonneg_left him hc)) le_rfl
    _ = _ := by field_simp; ring

-- Spectral decomposition of the Hermitian resolvent.

theorem resolvent_spectral_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (z : ℂ) (hz : 0 < z.im) :
    (H - z • 1)⁻¹ = (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun i => ((hH.eigenvalues i : ℂ) - z)⁻¹) *
      (hH.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  let U := hH.eigenvectorUnitary
  let a : ι → ℂ := fun i => (hH.eigenvalues i : ℂ) - z
  have hu : (U : Matrix ι ι ℂ) * star (U : Matrix ι ι ℂ) = 1 := Unitary.coe_mul_star_self U
  have hv : star (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ) = 1 := Unitary.coe_star_mul_self U
  have hd : Matrix.diagonal a = Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) - z • 1 := by
    ext i j
    by_cases h : i = j
    · subst j; simp [a]
    · simp [h]
  have hs : H - z • 1 = (U : Matrix ι ι ℂ) * Matrix.diagonal a * star (U : Matrix ι ι ℂ) := by
    change H - z • 1 = Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U (Matrix.diagonal a)
    rw [hd, map_sub, map_smul, map_one, ← hH.spectral_theorem]
  have ha : ∀ i, a i ≠ 0 := by
    intro i hi
    have hm := congrArg Complex.im hi
    simp [a] at hm
    linarith
  have hi : (Matrix.diagonal a)⁻¹ = Matrix.diagonal (fun i => (a i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal]
    simp [ha]
  rw [hs, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    Matrix.inv_eq_right_inv hu, Matrix.inv_eq_right_inv hv, hi]
  exact (Matrix.mul_assoc _ _ _).symm

theorem quadratic_factor {ι κ : Type*} [Fintype ι] [Fintype κ]
    (F : Matrix ι κ ℂ) (R : Matrix κ κ ℂ) (v : ι → ℂ) :
    star v ⬝ᵥ ((F * R * Fᴴ) *ᵥ v) =
      star (Fᴴ *ᵥ v) ⬝ᵥ (R *ᵥ (Fᴴ *ᵥ v)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  rw [← Matrix.conjTranspose_conjTranspose F, Matrix.vecMul_conjTranspose, star_star]
  simp only [Matrix.conjTranspose_conjTranspose]

theorem quadratic_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℂ) (v : ι → ℂ) :
    star v ⬝ᵥ ((Matrix.diagonal d) *ᵥ v) =
      ∑ i, (Complex.normSq (v i) : ℂ) * d i := by
  simp only [dotProduct, Pi.star_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.normSq_eq_conj_mul_self, Matrix.mulVec_diagonal]
  change (starRingEnd ℂ) (v i) * (d i * v i) = (starRingEnd ℂ) (v i) * v i * d i
  ring

theorem resolvent_quadratic_spectrum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (z : ℂ) (hz : 0 < z.im) (v : ι → ℂ) :
    star v ⬝ᵥ ((H - z • 1)⁻¹ *ᵥ v) =
      ∑ i, (Complex.normSq (((hH.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *ᵥ v) i) : ℂ) *
        ((hH.eigenvalues i : ℂ) - z)⁻¹ := by
  rw [resolvent_spectral_matrix H hH z hz, quadratic_factor, quadratic_diagonal]

theorem schur_quadratic_weighted {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (K : Matrix ι ι ℂ) (hK : K.IsHermitian)
    (F : Matrix ι κ ℂ) (H : Matrix κ κ ℂ) (hH : H.IsHermitian)
    (v : ι → ℂ) (E eta : ℝ) (he : 0 < eta) :
    star v ⬝ᵥ ((K + F * (H - ((E : ℂ) + Complex.I * eta) • 1)⁻¹ * Fᴴ) *ᵥ v) =
      weightedForm (star v ⬝ᵥ (K *ᵥ v)).re
        (fun i => hH.eigenvalues i - E)
        (fun i => Complex.normSq (((hH.eigenvectorUnitary : Matrix κ κ ℂ)ᴴ *ᵥ (Fᴴ *ᵥ v)) i)) eta := by
  have hk : ((star v ⬝ᵥ (K *ᵥ v)).re : ℂ) = star v ⬝ᵥ (K *ᵥ v) := by
    apply Complex.ext
    · rfl
    · exact (hK.im_star_dotProduct_mulVec_self v).symm
  rw [Matrix.add_mulVec, dotProduct_add, quadratic_factor,
    resolvent_quadratic_spectrum H hH _ (by simpa using he)]
  unfold weightedForm
  rw [hk]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 2
  push_cast
  ring

theorem schur_quadratic_height {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (K : Matrix ι ι ℂ) (hK : K.IsHermitian)
    (F : Matrix ι κ ℂ) (H : Matrix κ κ ℂ) (hH : H.IsHermitian)
    (v : ι → ℂ) (E eta eta0 : ℝ) (he : 0 < eta) (he0 : eta ≤ eta0) :
    ‖star v ⬝ᵥ ((K + F * (H - ((E : ℂ) + Complex.I * eta) • 1)⁻¹ * Fᴴ) *ᵥ v)‖ ≤
      (eta0 / eta) *
      ‖star v ⬝ᵥ ((K + F * (H - ((E : ℂ) + Complex.I * eta0) • 1)⁻¹ * Fᴴ) *ᵥ v)‖ := by
  rw [schur_quadratic_weighted K hK F H hH v E eta he,
    schur_quadratic_weighted K hK F H hH v E eta0 (he.trans_le he0)]
  exact weightedForm_height _ _ _ (fun i => Complex.normSq_nonneg _) eta eta0 he he0

theorem auxiliary_inverse_isHermitian {n : Type*} [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    (auxiliaryBlockInverse A).IsHermitian := by
  exact hA.neg.fromBlocks (by simp) Matrix.isHermitian_zero

theorem originalPencil_quadratic_height
    {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
    (B : Matrix p p ℂ) (A : Matrix n n ℂ) (X : Matrix n p ℂ)
    (hB : Bᴴ = B) (hA : Aᴴ = A) (hX : Xᴴ = Xᵀ)
    (v : p ⊕ (n ⊕ n) → ℂ) (E eta eta0 : ℝ) (he : 0 < eta) (he0 : eta ≤ eta0) :
    ‖star v ⬝ᵥ ((originalPencil B A X ((E : ℂ) + Complex.I * eta))⁻¹ *ᵥ v)‖ ≤
      (eta0 / eta) *
      ‖star v ⬝ᵥ ((originalPencil B A X ((E : ℂ) + Complex.I * eta0))⁻¹ *ᵥ v)‖ := by
  rw [originalPencil_inverse_eq B A X _ hB hA hX (by simpa using he),
    originalPencil_inverse_eq B A X _ hB hA hX (by simpa using he.trans_le he0)]
  simp only [originalPencilInverse_eq_factor, schurFactorRow_eq_adjoint A X hA hX, physicalShift]
  exact schur_quadratic_height _
    (Matrix.isHermitian_zero.fromBlocks (by simp) (auxiliary_inverse_isHermitian A hA))
    _ _ (physical_quadratic_isHermitian B A X hB hA hX) v E eta eta0 he he0

theorem real_originalPencil_quadratic_height
    {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
    (B : Matrix p p ℝ) (A : Matrix n n ℝ) (X : Matrix n p ℝ)
    (hB : Bᵀ = B) (hA : Aᵀ = A)
    (v : p ⊕ (n ⊕ n) → ℂ) (E eta eta0 : ℝ) (he : 0 < eta) (he0 : eta ≤ eta0) :
    ‖star v ⬝ᵥ ((originalPencil (B.map Complex.ofReal) (A.map Complex.ofReal)
      (X.map Complex.ofReal) ((E : ℂ) + Complex.I * eta))⁻¹ *ᵥ v)‖ ≤
      (eta0 / eta) * ‖star v ⬝ᵥ ((originalPencil (B.map Complex.ofReal) (A.map Complex.ofReal)
      (X.map Complex.ofReal) ((E : ℂ) + Complex.I * eta0))⁻¹ *ᵥ v)‖ := by
  exact originalPencil_quadratic_height _ _ _ (real_symmetric_matrix_hermitian B hB)
    (real_symmetric_matrix_hermitian A hA) (real_matrix_adjoint_transpose X) v E eta eta0 he he0

end AnisotropicLocalLaws
