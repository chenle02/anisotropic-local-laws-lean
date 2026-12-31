import Mathlib
import AnisotropicLocalLaws.LinearAlgebra.TraceFrobenius

/-! # Scalar trace maps

`scalarF1` is the trace of the shifted physical inverse divided by the auxiliary dimension.
`scalarF2` is the negative normalized trace of A (1 + t A)⁻¹.
-/


namespace AnisotropicLocalLaws.ScalarNet

open Set Filter Finset
open scoped Topology Matrix Matrix.Norms.L2Operator


/-! ### Normalized trace maps -/

section Substitution

variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]

/-- The trace of `(B - z - t2)⁻¹`, normalized by the auxiliary dimension. -/
noncomputable def scalarF1 (B : Matrix p p ℂ) (z t2 : ℂ) : ℂ :=
  (((Fintype.card n : ℝ)⁻¹ : ℝ) : ℂ) * Matrix.trace (B - z • 1 - t2 • 1)⁻¹

/-- The negative trace of `A (1 + t1 A)⁻¹`, normalized by its dimension. -/
noncomputable def scalarF2 (A : Matrix n n ℂ) (t1 : ℂ) : ℂ :=
  -((((Fintype.card n : ℝ)⁻¹ : ℝ) : ℂ) * Matrix.trace (A * (1 + t1 • A)⁻¹))

end Substitution


end AnisotropicLocalLaws.ScalarNet
