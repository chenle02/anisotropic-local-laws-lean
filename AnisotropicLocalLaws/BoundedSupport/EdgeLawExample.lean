import AnisotropicLocalLaws.BoundedSupport.EdgeLawEntries
import AnisotropicLocalLaws.Truncation.MomentConditions

/-! # Inverting a scalar identity matrix

`edgeLaw_scalar_inv` computes the matrix inverse of a real scalar multiple of the identity.
The formula also covers zero scalars and empty matrices through the matrix inverse convention.
-/


open MeasureTheory Set Filter
open scoped Matrix Matrix.Norms.L2Operator Topology

namespace AnisotropicLocalLaws

theorem edgeLaw_scalar_inv {n : ℕ} (c : ℝ) :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = c⁻¹ • 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, mul_one]

end AnisotropicLocalLaws
