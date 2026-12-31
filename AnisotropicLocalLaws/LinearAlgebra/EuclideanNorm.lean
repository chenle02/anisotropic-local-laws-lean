import AnisotropicLocalLaws.LinearAlgebra.PencilNorm

/-! # Euclidean vector norms

`euclideanNorm` equips coordinate vectors with their Euclidean norm.
`euclideanNorm_mulVec_le` bounds matrix action by the induced operator norm.
-/


open scoped Matrix Matrix.Norms.L2Operator BigOperators ComplexInnerProductSpace

namespace AnisotropicLocalLaws

noncomputable def euclideanNorm {n : Type*} [Fintype n] (v : n → ℂ) : ℝ :=
  ‖(EuclideanSpace.equiv n ℂ).symm v‖

theorem euclideanNorm_nonneg {n : Type*} [Fintype n] (v : n → ℂ) :
    0 ≤ euclideanNorm v := norm_nonneg _

theorem euclideanNorm_mulVec_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℂ) (v : n → ℂ) :
    euclideanNorm (A *ᵥ v) ≤ ‖A‖ * euclideanNorm v :=
  Matrix.l2_opNorm_mulVec A ((EuclideanSpace.equiv n ℂ).symm v)

end AnisotropicLocalLaws
