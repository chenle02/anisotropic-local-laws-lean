import Mathlib
import AnisotropicLocalLaws.Dyson.Existence
import AnisotropicLocalLaws.LinearAlgebra.InverseTranspose
import AnisotropicLocalLaws.LinearAlgebra.RealNoiseNorm
import AnisotropicLocalLaws.Probability.LeibnizCount
import AnisotropicLocalLaws.SampleNorm.NormBound
import AnisotropicLocalLaws.Stieltjes.LocalCount

/-! # Hermitian eigenvalues and the operator norm

`herm_eig_le_norm` bounds the absolute value of each Hermitian eigenvalue.
The bound uses the induced Euclidean operator norm.
-/


namespace AnisotropicLocalLaws.HermitianEigenvalueBound

section Arrays

open MeasureTheory Set Filter
open scoped Topology ComplexOrder

section Loewner

open scoped Matrix.Norms.L2Operator
open Matrix

/-- Every eigenvalue of a complex Hermitian matrix is bounded by its operator norm. -/
theorem herm_eig_le_norm {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ)
    (hH : H.IsHermitian) (i : ι) : |hH.eigenvalues i| ≤ ‖H‖ := by
  have hspec := hH.spectral_theorem
  have hn : ‖H‖ = ‖(RCLike.ofReal ∘ hH.eigenvalues : ι → ℂ)‖ := by
    conv_lhs => rw [hspec]
    simp only [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
      CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
  have h := norm_le_pi_norm (RCLike.ofReal ∘ hH.eigenvalues : ι → ℂ) i
  rw [← hn] at h
  simpa [Complex.norm_real, Real.norm_eq_abs] using h

end Loewner

end Arrays

end AnisotropicLocalLaws.HermitianEigenvalueBound
