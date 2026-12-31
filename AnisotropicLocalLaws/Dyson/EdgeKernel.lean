import Mathlib
import AnisotropicLocalLaws.Dyson.EdgeBranch
import AnisotropicLocalLaws.LinearAlgebra.ScalarNet

/-! # A difference kernel for the trace transform

`pKernel` is the normalized sum of products of two scalar resolvents.
`pC_sub` factors the difference of two trace transforms through this kernel
when both parameters avoid the spectral values.
-/

open Set Filter Topology ComplexConjugate

noncomputable section

namespace AnisotropicLocalLaws.EdgeKernel

/-! ### Difference kernel -/

section Residual

open AnisotropicLocalLaws.EdgeCoefficients AnisotropicLocalLaws.TraceFunctional

variable {κ ι : Type*} [Fintype κ] [Nonempty κ] [Fintype ι] [Nonempty ι] [DecidableEq ι]
  {τ N sStar ρ ωStar EStar : ℝ} {d : κ → ℝ} {v : ι → ℝ} {hB : ℂ → ℂ}

/-- The difference kernel `K(a, b) = N⁻¹ ∑ ((v_i - a)(v_i - b))⁻¹`. -/
def pKernel {ι : Type*} [Fintype ι] (N : ℝ) (v : ι → ℝ) (a b : ℂ) : ℂ :=
  (N : ℂ)⁻¹ * ∑ i, (((v i : ℂ) - a) * ((v i : ℂ) - b))⁻¹

omit [Nonempty κ] [Fintype κ] [Nonempty ι] [DecidableEq ι] in
theorem pC_sub {N : ℝ} {v : ι → ℝ} {a b : ℂ} (ha : ∀ i, (v i : ℂ) - a ≠ 0)
    (hb : ∀ i, (v i : ℂ) - b ≠ 0) :
    AnisotropicLocalLaws.EdgeBranch.pC N v a - AnisotropicLocalLaws.EdgeBranch.pC N v b
      = (a - b) * pKernel N v a b := by
  unfold AnisotropicLocalLaws.EdgeBranch.pC pKernel
  rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := ha i
  have h2 := hb i
  field_simp
  ring

end Residual

end AnisotropicLocalLaws.EdgeKernel
