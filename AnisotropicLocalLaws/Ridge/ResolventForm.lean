import AnisotropicLocalLaws.Examples.NoAtom
import AnisotropicLocalLaws.LocalLaw.EventualRegularity
import AnisotropicLocalLaws.Ridge.SeparableCovariance

/-! # Positive penalties and resolvents

`positive_penalty` proves positive definiteness and invertibility for a positive definite penalty.
`ridge_invertible` treats positive scalar penalties, and `ridge_resolvent` gives the
resolvent identity and both inverse identities.
-/

open scoped Matrix

namespace AnisotropicLocalLaws

variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p]

/-- A positive semidefinite weight and a positive definite penalty give a positive definite,
invertible regularized covariance matrix for any symmetric factor S. -/
theorem positive_penalty {S V : Matrix p p ℝ} {A : Matrix n n ℝ}
    (hA : A.PosSemidef) (hS : Sᵀ = S) (hV : V.PosDef) (Z : Matrix n p ℝ) :
    (S * Zᵀ * A * Z * S + V).PosDef ∧ IsUnit (S * Zᵀ * A * Z * S + V) := by
  have hgram : (S * Zᵀ * A * Z * S).PosSemidef := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, hS, Matrix.mul_assoc] using hA.conjTranspose_mul_mul_same (Z * S)
  have hp := Matrix.PosDef.posSemidef_add hgram hV
  exact ⟨hp, hp.isUnit⟩

/-- For a positive semidefinite weight and positive scalar penalty, the regularized matrix
is invertible for any symmetric factor S, including a singular one. -/
theorem ridge_invertible {S : Matrix p p ℝ} {A : Matrix n n ℝ} {v : ℝ}
    (hA : A.PosSemidef) (hS : Sᵀ = S) (hv : 0 < v) (Z : Matrix n p ℝ) :
    IsUnit (S * Zᵀ * A * Z * S + v • (1 : Matrix p p ℝ)) :=
  (positive_penalty hA hS (Matrix.PosDef.one.smul hv) Z).2

/-- For a positive semidefinite weight, symmetric factor and positive scalar penalty,
the ridge inverse equals the resolvent at the negative penalty and is a two-sided inverse. -/
theorem ridge_resolvent {S : Matrix p p ℝ} {A : Matrix n n ℝ} {v : ℝ}
    (hA : A.PosSemidef) (hS : Sᵀ = S) (hv : 0 < v) (Z : Matrix n p ℝ) :
    IsUnit (S * Zᵀ * A * Z * S + v • (1 : Matrix p p ℝ)) ∧
      ridgeQ S (v • (1 : Matrix p p ℝ)) A Z =
        (S * Zᵀ * A * Z * S - (-v) • (1 : Matrix p p ℝ))⁻¹ ∧
      (S * Zᵀ * A * Z * S + v • (1 : Matrix p p ℝ)) *
        ridgeQ S (v • (1 : Matrix p p ℝ)) A Z = 1 ∧
      ridgeQ S (v • (1 : Matrix p p ℝ)) A Z *
        (S * Zᵀ * A * Z * S + v • (1 : Matrix p p ℝ)) = 1 := by
  have hu := ridge_invertible hA hS hv Z
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hu
  exact ⟨hu, ridgeQ_smul_one S A Z v, Matrix.mul_nonsing_inv _ hd, Matrix.nonsing_inv_mul _ hd⟩

end AnisotropicLocalLaws
