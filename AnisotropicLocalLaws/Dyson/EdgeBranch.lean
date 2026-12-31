import Mathlib
import AnisotropicLocalLaws.Dyson.EdgeCoefficients
import AnisotropicLocalLaws.LinearAlgebra.MatrixBilinear

/-! # The complex trace transform of B

`pC` is the normalized sum of resolvents of real spectral values.
`pC_hasDerivAt` computes its derivative wherever all denominators are nonzero.
-/

open Set Filter Topology

noncomputable section

namespace AnisotropicLocalLaws.EdgeBranch

open AnisotropicLocalLaws.EdgeCoefficients AnisotropicLocalLaws.TraceFunctional

/-! ### Trace transform and derivative -/

section Canonical

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

omit [Nonempty ι] [DecidableEq ι] in
/-- `P_B(w) = N⁻¹ ∑ (v_i - w)⁻¹` on `ℂ`. -/
def pC (N : ℝ) (v : ι → ℝ) (w : ℂ) : ℂ := (N : ℂ)⁻¹ * ∑ i, ((v i : ℂ) - w)⁻¹

omit [Nonempty ι] [DecidableEq ι] in
theorem pC_hasDerivAt (N : ℝ) (v : ι → ℝ) {w : ℂ} (hw : ∀ i, (v i : ℂ) - w ≠ 0) :
    HasDerivAt (pC N v) ((N : ℂ)⁻¹ * ∑ i, (((v i : ℂ) - w) ^ 2)⁻¹) w := by
  have hs : HasDerivAt (fun u => ∑ i, ((v i : ℂ) - u)⁻¹)
      (∑ i, (((v i : ℂ) - w) ^ 2)⁻¹) w := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have h1 : HasDerivAt (fun u : ℂ => (v i : ℂ) - u) (-1) w := by
      simpa using (hasDerivAt_id w).const_sub (v i : ℂ)
    have h2 : HasDerivAt (fun u : ℂ => ((v i : ℂ) - u)⁻¹) (-(-1) / ((v i : ℂ) - w) ^ 2) w :=
      h1.inv (hw i)
    rw [neg_neg, one_div] at h2
    exact h2
  exact hs.const_mul _

end Canonical

universe u₁ u₂

end AnisotropicLocalLaws.EdgeBranch
