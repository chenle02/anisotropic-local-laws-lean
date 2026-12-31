import Mathlib
import ChallengeDefs.LocalLaw.EntrywiseCore

/-! Definitions copied from `AnisotropicLocalLaws.Truncation.UniformTransferCore` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter

open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

/-- The normalized matrix truncation at level `n^δ χ` for a model at one size. -/
noncomputable def truncModelZ {n : ℕ} (M : RowModel.{u} n) (δ : ℝ) :
    M.Ω → Matrix (Fin n) (Fin M.p) ℝ :=
  truncM M.μ M.Z ((n : ℝ) ^ δ * M.χ)

/-- At one size, the sum of the bilinear and averaged truncation differences
exceeds `n^ε/(n² Im z)` with probability at most n⁻ᴰ for every pair of real unit vectors. -/
def TransferBound {n : ℕ} (M : RowModel.{u} n) (δ ε D : ℝ) (z : ℂ) : Prop :=
  ∀ x y : Idx (Fin M.p) (Fin n) → ℝ, (∑ a, x a ^ 2) = 1 → (∑ a, y a ^ 2) = 1 →
    M.μ.real {ω | (n : ℝ) ^ ε * ((n : ℝ) ^ 2 * z.im)⁻¹ <
      ‖(fun a => (x a : ℂ)) ⬝ᵥ (Jmat M.B M.A z (M.Z ω) -
        Jmat M.B M.A z (truncModelZ M δ ω)).mulVec (fun a => (y a : ℂ))‖ +
      ‖mn M.B M.A z (M.Z ω) - mn M.B M.A z (truncModelZ M δ ω)‖} ≤ (n : ℝ) ^ (-D)

end AnisotropicLocalLaws
