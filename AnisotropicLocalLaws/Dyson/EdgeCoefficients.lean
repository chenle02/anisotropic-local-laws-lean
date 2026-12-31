import Mathlib
import AnisotropicLocalLaws.Dyson.TraceFunctional

/-! # Complex scalar self-energy and its derivative

`cQA` is the normalized rational self-energy associated with real spectral values.
`cBeta` is the corresponding sum with squared numerators and denominators.
`hasDerivAt_cQA` identifies the derivative as minus this sum away from poles.
-/

open Set

noncomputable section

namespace AnisotropicLocalLaws.EdgeCoefficients

variable {κ ι : Type*} [Fintype κ] [Nonempty κ] [Fintype ι] [Nonempty ι]

/-! ### Scalar transforms -/

/-- `β(z) = n⁻¹ ∑ d_i²/(1 + d_i z)²` on the complex plane. -/
noncomputable def cBeta (n : ℝ) (d : κ → ℝ) (z : ℂ) : ℂ :=
  (n : ℂ)⁻¹ * ∑ i, ((d i : ℂ)) ^ 2 / (1 + (d i : ℂ) * z) ^ 2

/-- The complex self-energy `q_A(z) = n⁻¹ ∑ d_i/(1 + d_i z)`. -/
noncomputable def cQA (n : ℝ) (d : κ → ℝ) (z : ℂ) : ℂ :=
  (n : ℂ)⁻¹ * ∑ i, (d i : ℂ) / (1 + (d i : ℂ) * z)

omit [Nonempty κ] in
/-- Away from the poles, the derivative of `cQA` is `-cBeta`. -/
theorem hasDerivAt_cQA (n : ℝ) (d : κ → ℝ) {z : ℂ}
    (hp : ∀ i, 1 + (d i : ℂ) * z ≠ 0) :
    HasDerivAt (cQA n d) (-cBeta n d z) z := by
  have key : ∀ i ∈ (Finset.univ : Finset κ),
      HasDerivAt (fun w : ℂ => (d i : ℂ) / (1 + (d i : ℂ) * w))
        (-((d i : ℂ) ^ 2 / (1 + (d i : ℂ) * z) ^ 2)) z := by
    intro i _
    have hden : HasDerivAt (fun w : ℂ => 1 + (d i : ℂ) * w) (d i : ℂ) z := by
      simpa using ((hasDerivAt_id z).const_mul (d i : ℂ)).const_add 1
    have h1 := (hasDerivAt_const z (d i : ℂ)).div hden (hp i)
    have heq : ((0 : ℂ) * (1 + (d i : ℂ) * z) - (d i : ℂ) * (d i : ℂ))
          / (1 + (d i : ℂ) * z) ^ 2
        = -((d i : ℂ) ^ 2 / (1 + (d i : ℂ) * z) ^ 2) := by ring
    rwa [heq] at h1
  have hsum : HasDerivAt (fun w : ℂ => ∑ i, (d i : ℂ) / (1 + (d i : ℂ) * w))
      (∑ i, -((d i : ℂ) ^ 2 / (1 + (d i : ℂ) * z) ^ 2)) z :=
    HasDerivAt.fun_sum key
  rw [Finset.sum_neg_distrib] at hsum
  have h3 := hsum.const_mul ((n : ℂ)⁻¹)
  rw [mul_neg] at h3
  exact h3

end AnisotropicLocalLaws.EdgeCoefficients
