import AnisotropicLocalLaws.Dyson.RealBranch
import AnisotropicLocalLaws.Ridge.Linearization

/-! # Scalar and nonscalar ridge penalties

`ridgeQ_smul_one` identifies a scalar penalty with a resolvent at a negative real parameter.
`eq_neg_smul_of_inv_eq` recovers a scalar penalty from equality of inverses.
`ridgeQ_eq_resolvent_complex` and `ridgeQ_not_resolvent` show that an invertible regularized
matrix with a nonscalar penalty cannot have the same inverse as a scalar spectral shift.
-/

open scoped Matrix

namespace AnisotropicLocalLaws

section Field
variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Field 𝕜]

/-- If `S + V` is invertible and `(S + V)⁻¹ = (S - z)⁻¹`, then `V = -z I`. -/
theorem eq_neg_smul_of_inv_eq {S V : Matrix ι ι 𝕜} (hU : IsUnit (S + V).det) {z : 𝕜}
    (h : (S + V)⁻¹ = (S - z • (1 : Matrix ι ι 𝕜))⁻¹) : V = (-z) • (1 : Matrix ι ι 𝕜) := by
  by_cases h1 : IsUnit (S - z • (1 : Matrix ι ι 𝕜)).det
  · have h2 : (S + V)⁻¹⁻¹ = (S - z • (1 : Matrix ι ι 𝕜))⁻¹⁻¹ := by rw [h]
    rw [Matrix.nonsing_inv_nonsing_inv _ hU, Matrix.nonsing_inv_nonsing_inv _ h1,
      sub_eq_add_neg] at h2
    rw [add_left_cancel h2, neg_smul]
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ h1] at h
    have h2 : (1 : Matrix ι ι 𝕜) = 0 := by
      rw [← Matrix.mul_nonsing_inv _ hU, h, mul_zero]
    have h3 : ∀ M : Matrix ι ι 𝕜, M = 0 := fun M => by rw [← mul_one M, h2, mul_zero]
    rw [h3 V, h3 ((-z) • (1 : Matrix ι ι 𝕜))]

end Field

section Ridge
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]

omit [DecidableEq n] in
/-- A scalar penalty `ςI` gives the resolvent of `Sh * ZᵀAZ * Sh` at `-ς`,
for every real ς, weight A and factor Sh. -/
theorem ridgeQ_smul_one (Sh : Matrix p p ℝ) (A : Matrix n n ℝ) (Z : Matrix n p ℝ) (ς : ℝ) :
    ridgeQ Sh (ς • (1 : Matrix p p ℝ)) A Z =
      (Sh * Zᵀ * A * Z * Sh - (-ς) • (1 : Matrix p p ℝ))⁻¹ := by
  rw [ridgeQ, neg_smul, sub_neg_eq_add]

omit [Fintype p] in
/-- A real matrix whose complexification is a complex multiple of the identity is a real multiple
of the identity. -/
theorem eq_re_smul_one_of_cx {V : Matrix p p ℝ} {z : ℂ}
    (h : cx V = z • (1 : Matrix p p ℂ)) : V = z.re • (1 : Matrix p p ℝ) := by
  ext i j
  have h1 := congrArg (fun M : Matrix p p ℂ => (M i j).re) h
  by_cases hij : i = j
  · subst hij
    simpa [Matrix.one_apply] using h1
  · simpa [Matrix.one_apply, hij] using h1

omit [DecidableEq n] in
/-- If `Σ^{1/2} Zᵀ A Z Σ^{1/2} + V` is invertible and `Q_V` is the resolvent of
`Σ^{1/2} Zᵀ A Z Σ^{1/2}` at a complex `z`, then `V = -(Re z) I_p`. -/
theorem ridgeQ_eq_resolvent_complex {Sh V : Matrix p p ℝ} {A : Matrix n n ℝ} {Z : Matrix n p ℝ}
    (hU : IsUnit (Sh * Zᵀ * A * Z * Sh + V)) {z : ℂ}
    (h : cx (ridgeQ Sh V A Z) = (cx (Sh * Zᵀ * A * Z * Sh) - z • (1 : Matrix p p ℂ))⁻¹) :
    V = (-z.re) • (1 : Matrix p p ℝ) := by
  have hd : IsUnit (Sh * Zᵀ * A * Z * Sh + V).det := (Matrix.isUnit_iff_isUnit_det _).mp hU
  have e : cx (Sh * Zᵀ * A * Z * Sh + V) = cx (Sh * Zᵀ * A * Z * Sh) + cx V := by
    ext i j; simp
  have hc : IsUnit (cx (Sh * Zᵀ * A * Z * Sh) + cx V).det := by
    rw [← e, show (cx (Sh * Zᵀ * A * Z * Sh + V)).det = ((Sh * Zᵀ * A * Z * Sh + V).det : ℂ) from
      (Complex.ofRealHom.map_det _).symm]
    exact isUnit_iff_ne_zero.mpr (by exact_mod_cast hd.ne_zero)
  rw [ridgeQ, ← cx_nonsing_inv, e] at h
  have h1 := eq_re_smul_one_of_cx (eq_neg_smul_of_inv_eq hc h)
  rwa [Complex.neg_re] at h1

omit [DecidableEq n] in
/-- If the penalty V is nonscalar and `Sh * ZᵀAZ * Sh + V` is invertible,
its inverse differs from the resolvent of `Sh * ZᵀAZ * Sh` at every complex parameter. -/
theorem ridgeQ_not_resolvent {Sh V : Matrix p p ℝ} {A : Matrix n n ℝ} {Z : Matrix n p ℝ}
    (hV : ∀ c : ℝ, V ≠ c • (1 : Matrix p p ℝ)) (hU : IsUnit (Sh * Zᵀ * A * Z * Sh + V)) (z : ℂ) :
    cx (ridgeQ Sh V A Z) ≠ (cx (Sh * Zᵀ * A * Z * Sh) - z • (1 : Matrix p p ℂ))⁻¹ :=
  fun h => hV _ (ridgeQ_eq_resolvent_complex hU h)

end Ridge

end AnisotropicLocalLaws
