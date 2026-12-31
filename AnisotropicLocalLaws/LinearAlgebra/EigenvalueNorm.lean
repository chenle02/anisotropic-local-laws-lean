import Mathlib
import AnisotropicLocalLaws.Dyson.ProxyNorm
import AnisotropicLocalLaws.LinearAlgebra.HeightFamily
import AnisotropicLocalLaws.LinearAlgebra.ScalarNetSpectrum
import AnisotropicLocalLaws.LinearAlgebra.TraceDifference
import AnisotropicLocalLaws.Probability.Lyapunov
import AnisotropicLocalLaws.SampleNorm.NormBound
import AnisotropicLocalLaws.Stieltjes.LocalCount

/-! # Operator norm from eigenvalue bounds

`norm_le_of_eigenvalues` bounds the operator norm of a real symmetric matrix.
A nonnegative bound on the absolute values of all eigenvalues suffices.
-/


open Matrix MeasureTheory ProbabilityTheory Set Filter
open scoped Matrix Matrix.Norms.L2Operator BigOperators Topology

noncomputable section

namespace AnisotropicLocalLaws.EigenvalueNorm

set_option autoImplicit false


section Trimming

open AnisotropicLocalLaws.EdgeCoefficients AnisotropicLocalLaws.TraceFunctional

/-- The operator norm of a real symmetric matrix is at most any bound on its eigenvalues. -/
theorem norm_le_of_eigenvalues {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℝ)
    (hA : A.IsHermitian) {M : ℝ} (hM : 0 ≤ M) (h : ∀ j, |hA.eigenvalues j| ≤ M) :
    ‖A‖ ≤ M := by
  have hspec : A = Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary
      (Matrix.diagonal hA.eigenvalues) := by
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using hA.spectral_theorem
  have hn : ‖A‖ = ‖hA.eigenvalues‖ := by
    conv_lhs => rw [hspec]
    simp only [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
      CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
  rw [hn]
  exact (pi_norm_le_iff_of_nonneg hM).mpr fun j => by rw [Real.norm_eq_abs]; exact h j

end Trimming


end AnisotropicLocalLaws.EigenvalueNorm
