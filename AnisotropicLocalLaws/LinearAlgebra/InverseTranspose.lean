import AnisotropicLocalLaws.LinearAlgebra.BlockProxy

/-! # Symmetry of the pencil inverse

`pencil_transpose` proves transpose symmetry of the linearization.
`inverse_transpose` transfers transpose symmetry to the matrix inverse.
`real_pencil_inverse_symmetric` also proves invertibility for positive imaginary part.
-/

open scoped Matrix
open AnisotropicLocalLaws

namespace AnisotropicLocalLaws

theorem pencil_transpose {p n 𝕜 : Type*} [Fintype n]
    [DecidableEq p] [DecidableEq n] [Ring 𝕜]
    (B : Matrix p p 𝕜) (A : Matrix n n 𝕜) (X : Matrix n p 𝕜) (z : 𝕜)
    (hB : B.transpose = B) (hA : A.transpose = A) :
    (originalPencil B A X z).transpose = originalPencil B A X z := by
  have hb (i j : p) : B j i = B i j := congrArg (fun M : Matrix p p 𝕜 => M i j) hB
  have ha (i j : n) : A j i = A i j := congrArg (fun M : Matrix n n 𝕜 => M i j) hA
  ext (i | i | i) (j | j | j) <;>
    simp [originalPencil, auxiliaryBlock, rowPair, colPair, Matrix.transpose_apply,
      Matrix.one_apply, hb, ha, eq_comm]

theorem inverse_transpose {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing 𝕜] (Q : Matrix ι ι 𝕜) (hQ : Q.transpose = Q) :
    Q⁻¹.transpose = Q⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, hQ]

theorem real_pencil_inverse_symmetric {p n : Type*} [Fintype p] [Fintype n]
    [DecidableEq p] [DecidableEq n]
    (B : Matrix p p ℝ) (A : Matrix n n ℝ) (X : Matrix n p ℝ) (z : ℂ)
    (hB : B.transpose = B) (hA : A.transpose = A) (hz : 0 < z.im) :
    let L := originalPencil (B.map Complex.ofReal) (A.map Complex.ofReal)
      (X.map Complex.ofReal) z
    IsUnit L ∧ L⁻¹.transpose = L⁻¹ := by
  dsimp
  constructor
  · exact originalPencil_isUnit _ _ _ z (real_symmetric_matrix_hermitian B hB)
      (real_symmetric_matrix_hermitian A hA) (real_matrix_adjoint_transpose X) hz
  · apply inverse_transpose
    apply pencil_transpose
    · rw [← Matrix.transpose_map, hB]
    · rw [← Matrix.transpose_map, hA]

end AnisotropicLocalLaws
