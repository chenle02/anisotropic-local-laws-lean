import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-! # Matrix inverse difference identities

`matrix_inverse_difference` expresses an inverse difference using one-sided inverses.
`matrix_adjoint_inverse_difference` gives both orders of the adjoint identity.
`projected_inverse_difference` specializes it to a projected skew-adjoint part.
-/


open scoped Matrix

namespace AnisotropicLocalLaws

/-- The inverse difference in the first matrix order; only the displayed
one-sided inverse equations are needed. -/
theorem matrix_inverse_difference
    {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Ring 𝕜]
    (A B G H : Matrix ι ι 𝕜) (hGA : G * A = 1) (hBH : B * H = 1) :
    G - H = G * (B - A) * H := by
  rw [mul_sub, sub_mul, Matrix.mul_assoc, hBH, mul_one, hGA, one_mul]

/-- The adjoint inverse difference in both matrix orders, given two-sided inverse equations. -/
theorem matrix_adjoint_inverse_difference
    {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [CommRing 𝕜] [StarRing 𝕜]
    (L G : Matrix ι ι 𝕜) (hGL : G * L = 1) (hLG : L * G = 1) :
    G - Gᴴ = G * (Lᴴ - L) * Gᴴ ∧
      G - Gᴴ = Gᴴ * (Lᴴ - L) * G := by
  have hLH : Lᴴ * Gᴴ = 1 := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_one] using
      congrArg Matrix.conjTranspose hGL
  have hHL : Gᴴ * Lᴴ = 1 := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_one] using
      congrArg Matrix.conjTranspose hLG
  constructor
  · exact matrix_inverse_difference L Lᴴ G Gᴴ hGL hLH
  · rw [mul_sub, sub_mul, hHL, one_mul, Matrix.mul_assoc, hLG, mul_one]

/-- A projected skew-adjoint part gives the inverse difference in both matrix orders. -/
theorem projected_inverse_difference
    {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [CommRing 𝕜] [StarRing 𝕜]
    (L G P : Matrix ι ι 𝕜) (c : 𝕜)
    (hGL : G * L = 1) (hLG : L * G = 1)
    (hskew : Lᴴ - L = c • P) :
    G - Gᴴ = c • (G * P * Gᴴ) ∧
      G - Gᴴ = c • (Gᴴ * P * G) := by
  obtain ⟨hleft, hright⟩ := matrix_adjoint_inverse_difference L G hGL hLG
  constructor
  · simpa only [hskew, Matrix.mul_smul, Matrix.smul_mul] using hleft
  · simpa only [hskew, Matrix.mul_smul, Matrix.smul_mul] using hright

end AnisotropicLocalLaws
