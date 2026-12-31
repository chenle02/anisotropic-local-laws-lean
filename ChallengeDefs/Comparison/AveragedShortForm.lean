import Mathlib
import ChallengeDefs.Comparison.UniformRegions

/-! Definitions copied from `AnisotropicLocalLaws.Comparison.AveragedShortForm` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Set

open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

/-- The error `Ψ² / (g + Ψ)`. -/
noncomputable def shortErr {U : ℕ → Type*} (z : ∀ n, U n → ℂ) (im_m g : ∀ n, U n → ℝ)
    (n : ℕ) (u : U n) : ℝ :=
  PsiT z im_m n u ^ 2 / (g n u + PsiT z im_m n u)

/-- The constant in `Cm n^(-1/2) + Ψ ≤ shortJ c Cm * Ψ`. -/
noncomputable def shortJ (c Cm : ℝ) : ℝ := Cm / √c + 1

/-- The constant in `Φ ≤ shortL c Cm P * Ψ`, where `Ψ ≤ P`. -/
noncomputable def shortL (c Cm P : ℝ) : ℝ := (1 + shortJ c Cm * P) ^ 3 * (3 * shortJ c Cm)

/-- The constant of `compErr_le_shortErr`, where `Ψ ≤ P` and `g ≤ Cg`. -/
noncomputable def shortK (c Cm P Cg : ℝ) : ℝ := 3 * (Cg + P) + shortL c Cm P ^ 2

/-- The probability that the averaged error exceeds `n^ε Ψ(z)² / (g + Ψ(z))` is at most
`n^(-D)`, for one model and one spectral parameter. -/
def ShortLawAt {n : ℕ} (M : RowModel.{u} n) (ε D g : ℝ) (z : ℂ) : Prop :=
  M.μ.real {ω | (n : ℝ) ^ ε * (PsiM M z ^ 2 / (g + PsiM M z)) <
    ‖mn M.B M.A z (M.Z ω) - mdet M.B M.A z‖} ≤ (n : ℝ) ^ (-D)

end AnisotropicLocalLaws
