import AnisotropicLocalLaws.BoundedSupport.ExteriorAndBulk
import AnisotropicLocalLaws.Component.BulkLowerBound
import AnisotropicLocalLaws.Dyson.LimitingMeasure
import AnisotropicLocalLaws.Stability.Nets
import AnisotropicLocalLaws.Truncation.MomentConditions

/-! # Identity-matrix formulas

`cx_one_id` and `inv_smul_one_id` describe complexification and inversion of scalar matrices.
`ninv_trace_smul_one` computes their normalized trace, and `phi_id` gives φ(u) = (1 + u)⁻¹
for the identity matrix.
-/

open MeasureTheory Filter
open scoped Topology Matrix Matrix.Norms.L2Operator

namespace AnisotropicLocalLaws

section Id
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem cx_one_id : cx (1 : Matrix ι ι ℝ) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [h, Matrix.one_apply]

theorem inv_smul_one_id (a : ℂ) : (a • (1 : Matrix ι ι ℂ))⁻¹ = a⁻¹ • 1 := by
  by_cases ha : a = 0
  · rw [ha, zero_smul, inv_zero, zero_smul, Matrix.inv_zero]
  · apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ ha, one_smul, one_mul]

theorem ninv_trace_smul_one [Nonempty ι] (a : ℂ) :
    ninv ι * Matrix.trace (a • (1 : Matrix ι ι ℂ)) = a := by
  have h : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [ninv, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
  field_simp

theorem phi_id [Nonempty ι] (u : ℂ) : phi (1 : Matrix ι ι ℝ) u = (1 + u)⁻¹ := by
  have h : Rof (1 : Matrix ι ι ℝ) u = (1 + u)⁻¹ • 1 := by
    rw [Rof, cx_one_id, ← inv_smul_one_id, add_smul, one_smul]
  rw [phi, h, cx_one_id, one_mul, ninv_trace_smul_one]

end Id

end AnisotropicLocalLaws
