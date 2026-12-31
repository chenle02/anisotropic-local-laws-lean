import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.MeasureTheory.OuterMeasure.Basic
import AnisotropicLocalLaws.LinearAlgebra.PencilHeight

/-! # Quadratic resolvent differences and polarization

`schur_quadratic_difference` bounds a quadratic form as the imaginary part decreases.
`quadratic_polarization` recovers bilinear forms from four quadratic forms.
`real_originalPencil_quadratic_difference` applies the bound to the real linearization.
-/

open scoped Matrix Matrix.Norms.L2Operator BigOperators InnerProductSpace
open AnisotropicLocalLaws

namespace AnisotropicLocalLaws

theorem schur_quadratic_difference {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (K : Matrix ι ι ℂ) (hK : K.IsHermitian)
    (F : Matrix ι κ ℂ) (H : Matrix κ κ ℂ) (hH : H.IsHermitian)
    (v : ι → ℂ) (E eta eta0 : ℝ) (he : 0 < eta) (he0 : eta ≤ eta0) :
    ‖star v ⬝ᵥ ((K + F * (H - ((E : ℂ) + Complex.I * eta) • 1)⁻¹ * Fᴴ) *ᵥ v) -
      star v ⬝ᵥ ((K + F * (H - ((E : ℂ) + Complex.I * eta0) • 1)⁻¹ * Fᴴ) *ᵥ v)‖ ≤
      ((eta0-eta) / eta) *
      (star v ⬝ᵥ ((K + F * (H - ((E : ℂ) + Complex.I * eta0) • 1)⁻¹ * Fᴴ) *ᵥ v)).im := by
  rw [schur_quadratic_weighted K hK F H hH v E eta he,
    schur_quadratic_weighted K hK F H hH v E eta0 (he.trans_le he0)]
  exact weightedForm_difference_bound _ _ _ (fun i => Complex.normSq_nonneg _) eta eta0 he he0

theorem originalPencil_quadratic_difference
    {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
    (B : Matrix p p ℂ) (A : Matrix n n ℂ) (X : Matrix n p ℂ)
    (hB : Bᴴ = B) (hA : Aᴴ = A) (hX : Xᴴ = Xᵀ)
    (v : p ⊕ (n ⊕ n) → ℂ) (E eta eta0 : ℝ) (he : 0 < eta) (he0 : eta ≤ eta0) :
    ‖star v ⬝ᵥ ((originalPencil B A X ((E : ℂ) + Complex.I * eta))⁻¹ *ᵥ v) -
      star v ⬝ᵥ ((originalPencil B A X ((E : ℂ) + Complex.I * eta0))⁻¹ *ᵥ v)‖ ≤
      ((eta0-eta) / eta) *
      (star v ⬝ᵥ ((originalPencil B A X ((E : ℂ) + Complex.I * eta0))⁻¹ *ᵥ v)).im := by
  rw [originalPencil_inverse_eq B A X _ hB hA hX (by simpa using he),
    originalPencil_inverse_eq B A X _ hB hA hX (by simpa using he.trans_le he0)]
  simp only [originalPencilInverse_eq_factor, schurFactorRow_eq_adjoint A X hA hX, physicalShift]
  exact schur_quadratic_difference _
    (Matrix.isHermitian_zero.fromBlocks (by simp) (auxiliary_inverse_isHermitian A hA))
    _ _ (physical_quadratic_isHermitian B A X hB hA hX) v E eta eta0 he he0

noncomputable def quadratic {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) : ℂ :=
  star (v : ι → ℂ) ⬝ᵥ (M *ᵥ (v : ι → ℂ))

theorem quadratic_polarization {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (u w : EuclideanSpace ℂ ι) :
    star (u : ι → ℂ) ⬝ᵥ (M *ᵥ (w : ι → ℂ)) =
      (1/4 : ℂ) * ∑ j : Fin 4, (Complex.I ^ (j : ℕ))⁻¹ *
        quadratic M (u + Complex.I ^ (j : ℕ) • w) := by
  simpa only [quadratic, WithLp.ofLp_add, WithLp.ofLp_smul] using
    matrix_polarization_four M (u : ι → ℂ) (w : ι → ℂ)

theorem bilinear_of_polarization_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (u w : EuclideanSpace ℂ ι) (D : ℝ)
    (h : ∀ j : Fin 4, ‖quadratic M (u + Complex.I ^ (j : ℕ) • w)‖ ≤ D) :
    ‖star (u : ι → ℂ) ⬝ᵥ (M *ᵥ (w : ι → ℂ))‖ ≤ D := by
  rw [quadratic_polarization, norm_mul]
  have hc : ‖(1/4 : ℂ)‖ = (1/4 : ℝ) := by norm_num
  rw [hc]
  have hs : ‖∑ j : Fin 4, (Complex.I ^ (j : ℕ))⁻¹ *
      quadratic M (u + Complex.I ^ (j : ℕ) • w)‖ ≤ 4 * D := by
    calc
      _ ≤ ∑ j : Fin 4, ‖(Complex.I ^ (j : ℕ))⁻¹ *
          quadratic M (u + Complex.I ^ (j : ℕ) • w)‖ := norm_sum_le _ _
      _ = ∑ j : Fin 4, ‖quadratic M (u + Complex.I ^ (j : ℕ) • w)‖ := by
        simp only [norm_mul, norm_inv, norm_pow, Complex.norm_I, one_pow, inv_one, one_mul]
      _ ≤ ∑ _j : Fin 4, D := Finset.sum_le_sum (fun j _ => h j)
      _ = 4 * D := by simp
  linarith

noncomputable def resolventAt
    {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
    (B : Matrix p p ℝ) (A : Matrix n n ℝ) (X : Matrix n p ℝ) (E eta : ℝ) :=
  (originalPencil (B.map Complex.ofReal) (A.map Complex.ofReal)
    (X.map Complex.ofReal) ((E : ℂ) + Complex.I * eta))⁻¹

theorem real_originalPencil_quadratic_difference
    {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
    (B : Matrix p p ℝ) (A : Matrix n n ℝ) (X : Matrix n p ℝ)
    (hB : Bᵀ = B) (hA : Aᵀ = A)
    (v : p ⊕ (n ⊕ n) → ℂ) (E eta eta0 : ℝ) (he : 0 < eta) (he0 : eta ≤ eta0) :
    ‖star v ⬝ᵥ (resolventAt B A X E eta *ᵥ v) -
      star v ⬝ᵥ (resolventAt B A X E eta0 *ᵥ v)‖ ≤
      ((eta0-eta)/eta) * (star v ⬝ᵥ (resolventAt B A X E eta0 *ᵥ v)).im :=
  originalPencil_quadratic_difference _ _ _ (real_symmetric_matrix_hermitian B hB)
    (real_symmetric_matrix_hermitian A hA) (real_matrix_adjoint_transpose X)
    v E eta eta0 he he0

end AnisotropicLocalLaws
