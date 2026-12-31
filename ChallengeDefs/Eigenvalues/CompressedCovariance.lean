import Mathlib
import ChallengeDefs.Eigenvalues.AtomRigidity
import ChallengeDefs.Eigenvalues.AuxiliaryModel
import ChallengeDefs.Eigenvalues.FixedDistance
import ChallengeDefs.Truncation.Transfer

/-! Definitions copied from `AnisotropicLocalLaws.Eigenvalues.CompressedCovariance` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter ProbabilityTheory

open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

/-- The bound of `‖Z̃‖` that is used: `2√(1 + τ₀⁻¹) + 1`. -/
noncomputable def covCZ (τ₀ : ℝ) : ℝ := 2 * √(1 + τ₀⁻¹) + 1

/-- Every eigenvalue of `ZᵀAZ + B` lies at distance less than τ' from the deterministic support. -/
def distEvent (τ' : ℝ) (n : ℕ) (M : RowModel.{u} n) : Set M.Ω :=
  {ω | ∀ x ∈ spectrum ℝ ((M.Z ω)ᵀ * M.A * M.Z ω + M.B),
    Metric.infDist x (detLaw M.B M.A).support < τ'}

end AnisotropicLocalLaws
