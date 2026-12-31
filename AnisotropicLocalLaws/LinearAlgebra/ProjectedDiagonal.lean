import AnisotropicLocalLaws.LinearAlgebra.BlockProxy
import AnisotropicLocalLaws.LinearAlgebra.PencilNorm

/-! # Physical column energies of the resolvent

`pencilInverse` is the inverse linearization for real matrix data.
`projected_ward_column_energy` expresses physical column energy through a diagonal entry.
`projected_diagonal_im_nonneg` proves nonnegativity of its imaginary part.
-/


open scoped Matrix BigOperators
open Matrix

namespace AnisotropicLocalLaws.ProjectedDiagonal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section Pencil

variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]

variable (B : Matrix p p ℝ) (A : Matrix n n ℝ) (X : Matrix n p ℝ) (z : ℂ)

/-- The pencil inverse at `z`, for entrywise real data. -/
noncomputable def pencilInverse : Matrix (p ⊕ (n ⊕ n)) (p ⊕ (n ⊕ n)) ℂ :=
  (originalPencil (B.map Complex.ofReal) (A.map Complex.ofReal)
    (X.map Complex.ofReal) z)⁻¹

/-- The physical column energy is the diagonal imaginary part divided by height,
from the projected Ward identity in the `Gᴴ*P*G` order. -/
theorem projected_ward_column_energy (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im)
    (a : p ⊕ (n ⊕ n)) :
    ∑ μ : p, ‖pencilInverse B A X z (Sum.inl μ) a‖^2
      = (pencilInverse B A X z a a).im / z.im := by
  set G := pencilInverse B A X z with hG
  have hw := (real_originalPencil_projected_ward B A X z hB hA hz).2
  simp only [pencilInverse] at hG
  rw [← hG] at hw
  have hPG : ∀ x : p ⊕ (n ⊕ n),
      ((physicalProjection : Matrix (p ⊕ (n ⊕ n)) (p ⊕ (n ⊕ n)) ℂ) * G) x a
        = Sum.elim (fun μ => G (Sum.inl μ) a) (fun _ => (0 : ℂ)) x := by
    intro x
    cases x with
    | inl μ =>
      simp [physicalProjection, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    | inr ν =>
      simp [physicalProjection, Matrix.mul_apply, Fintype.sum_sum_type]
  have hrhs : (Gᴴ * (physicalProjection : Matrix (p ⊕ (n ⊕ n)) (p ⊕ (n ⊕ n)) ℂ) * G) a a
      = ((∑ μ : p, ‖G (Sum.inl μ) a‖^2 : ℝ) : ℂ) := by
    rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_sum_type]
    simp only [hPG, Sum.elim_inl, Sum.elim_inr, Matrix.conjTranspose_apply,
      mul_zero, Finset.sum_const_zero, add_zero]
    push_cast
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← starRingEnd_apply, RCLike.conj_mul]
    rfl
  have hlhs : matrixImaginaryPart G a a = ((G a a).im : ℂ) := by
    simp only [matrixImaginaryPart, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.conjTranspose_apply, smul_eq_mul]
    rw [mul_comm, ← div_eq_mul_inv]
    exact (Complex.im_eq_sub_conj _).symm
  have hentry := congrArg (fun M : Matrix (p ⊕ (n ⊕ n)) (p ⊕ (n ⊕ n)) ℂ => M a a) hw
  simp only [Matrix.smul_apply, smul_eq_mul, hlhs, hrhs] at hentry
  have hreal : (G a a).im = z.im * (∑ μ : p, ‖G (Sum.inl μ) a‖^2) := by
    exact_mod_cast hentry
  rw [eq_div_iff (ne_of_gt hz), mul_comm]
  exact hreal.symm

theorem projected_diagonal_im_nonneg (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im)
    (a : p ⊕ (n ⊕ n)) : 0 ≤ (pencilInverse B A X z a a).im := by
  have h := projected_ward_column_energy B A X z hB hA hz a
  have hnn : (0:ℝ) ≤ ∑ μ : p, ‖pencilInverse B A X z (Sum.inl μ) a‖^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [h, le_div_iff₀ hz] at hnn
  linarith

end Pencil

end AnisotropicLocalLaws.ProjectedDiagonal
