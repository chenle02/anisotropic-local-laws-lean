import Mathlib
import ChallengeDefs.BoundedSupport.Subdomains

/-! Definitions copied from `AnisotropicLocalLaws.Eigenvalues.FixedDistance` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Finset

open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

/-- The error `ϱ_Ψ² + Ψ² + Φ²/(g + Φ)`, with Φ evaluated at `Cm n^{-1/2} + Ψ`. -/
noncomputable def compErr {U : ℕ → Type*} (z : ∀ n, U n → ℂ) (im_m g : ∀ n, U n → ℝ) (Cm : ℝ)
    (n : ℕ) (u : U n) : ℝ :=
  rho2 z im_m (PsiT z im_m) n u + PsiT z im_m n u ^ 2 +
    PhiT z im_m (fun n u => Cm * (n : ℝ) ^ (-(1 / 2 : ℝ)) + PsiT z im_m n u)
        (fun n => Cm * (n : ℝ) ^ (-(1 / 2 : ℝ))) n u ^ 2 /
      (g n u + PhiT z im_m (fun n u => Cm * (n : ℝ) ^ (-(1 / 2 : ℝ)) + PsiT z im_m n u)
        (fun n => Cm * (n : ℝ) ^ (-(1 / 2 : ℝ))) n u)

end AnisotropicLocalLaws
