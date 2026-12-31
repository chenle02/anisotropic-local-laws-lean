import Mathlib
import ChallengeDefs.Comparison.MatchedLaw
import ChallengeDefs.Dyson.EquivalentDerivative
import ChallengeDefs.Dyson.SupportDecomposition
import ChallengeDefs.Eigenvalues.Atoms
import ChallengeDefs.Eigenvalues.OrderedEigenvalues
import ChallengeDefs.LinearStatistics.Steps

/-! Definitions copied from `AnisotropicLocalLaws.LocalLaw.UniformOutsideSpectrum` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Set

open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

/-- Bounded spectral parameters of positive height separated from the deterministic
support by `n^(-2/3 + τ)` and from its atoms by τA. -/
def ThetaRigM {n : ℕ} (M : RowModel.{u} n) (τ τA : ℝ) : Set ℂ :=
  {z | |z.re| ≤ τ⁻¹ ∧ 0 < z.im ∧ z.im ≤ τ⁻¹ ∧
    (n : ℝ) ^ (-(2 / 3 : ℝ) + τ) ≤ Metric.infDist z.re (detLaw M.B M.A).support ∧
    ∀ γ ∈ detAtoms M.B M.A, τA ≤ |z.re - γ|}

end AnisotropicLocalLaws
