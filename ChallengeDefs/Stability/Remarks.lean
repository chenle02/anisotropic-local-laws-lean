import Mathlib
import ChallengeDefs.Eigenvalues.OutsideLocation
import ChallengeDefs.Stability.Bulk
import ChallengeDefs.Stability.EdgeCase
import ChallengeDefs.Stability.Exterior

/-! Definitions copied from `AnisotropicLocalLaws.Stability.Remarks` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Set Topology

open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section Det

variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ}

/-- The next point of the grid `N⁻⁵ℕ` strictly above `z`, on the same vertical line. -/
noncomputable def nextPt (N : ℕ) (z : ℂ) : ℂ := ⟨z.re, nextIm (mesh N) z.im⟩

/-- The one-step stability property of Knowles-Yin (2017): for every admissible Stieltjes transform
and error, a residual bound at z and, below height one, the stability bound at the next
higher grid point imply the stability bound at z. -/
def GStepAt (B : Matrix p p ℝ) (A : Matrix n n ℝ) (S : ℕ → Set ℂ) (N : ℕ) (g : ℂ → ℝ)
    (C0 : ℝ) : Prop :=
  ∀ u : ℂ → ℂ, IsStieltjesOf ((Fintype.card p : ℝ) / Fintype.card n) u →
    ∀ δ : ℂ → ℝ, AdmOn (S N) N δ → ∀ z ∈ S N, ResidLe B A (u z) z (δ z) →
      (z.im < 1 → ‖u (nextPt N z) - mdet B A (nextPt N z)‖ ≤
        C0 * δ (nextPt N z) / (g (nextPt N z) + √(δ (nextPt N z)))) →
      ‖u z - mdet B A z‖ ≤ C0 * δ z / (g z + √(δ z))

end Det

end AnisotropicLocalLaws
