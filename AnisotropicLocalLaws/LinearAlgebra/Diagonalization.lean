import Mathlib
import AnisotropicLocalLaws.Dyson.EdgeBranch
import AnisotropicLocalLaws.LinearAlgebra.ScalarNet
import AnisotropicLocalLaws.Probability.ThreePointLaw

/-! # Orthogonal diagonalization of real symmetric matrices

`exists_diagonalization` writes a real symmetric matrix as U diag(d) Uᵀ.
The matrix U satisfies Uᵀ U = 1.
-/


open Set Filter Topology MeasureTheory

noncomputable section

namespace AnisotropicLocalLaws.Diagonalization

open AnisotropicLocalLaws.EdgeCoefficients AnisotropicLocalLaws.TraceFunctional


section MatrixModel

open Matrix

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]

/-- **Diagonalize `A`**: a real symmetric matrix is `U diag(d) Uᵀ` with `Uᵀ U = 1`. -/
theorem exists_diagonalization (A : Matrix n n ℝ) (hA : Aᵀ = A) :
    ∃ (U : Matrix n n ℝ) (d : n → ℝ), Uᵀ * U = 1 ∧ A = U * Matrix.diagonal d * Uᵀ := by
  have hH : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hA
  refine ⟨(hH.eigenvectorUnitary : Matrix n n ℝ), hH.eigenvalues, ?_, ?_⟩
  · have := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  · have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] at this
    have hd : (RCLike.ofReal ∘ hH.eigenvalues : n → ℝ) = hH.eigenvalues := by
      funext i
      simp
    rw [hd] at this
    exact this

end MatrixModel


end AnisotropicLocalLaws.Diagonalization
