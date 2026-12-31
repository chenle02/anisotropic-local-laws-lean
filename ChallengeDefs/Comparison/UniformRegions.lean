import Mathlib
import ChallengeDefs.Dyson.EquivalentDerivative
import ChallengeDefs.Eigenvalues.OrderedEigenvalues
import ChallengeDefs.Fluctuation.AlmostSureEntries
import ChallengeDefs.LinearStatistics.Steps
import ChallengeDefs.LocalLaw.UniformCore

/-! Definitions copied from `AnisotropicLocalLaws.Comparison.UniformRegions` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Set

open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

/-- The deterministic averaged comparison error at one model and spectral parameter. -/
noncomputable def comparisonErrorAt {n : ℕ} (M : RowModel.{u} n) (Cm g : ℝ) (z : ℂ) : ℝ :=
  compErr (U := fun _ => Unit) (fun _ _ => z) (fun _ _ => (mdet M.B M.A z).im)
    (fun _ _ => g) Cm n ()

/-- A finite-size probability bound for the averaged resolvent error at one spectral parameter. -/
def ComparisonLawAt {n : ℕ} (M : RowModel.{u} n) (ε D Cm g : ℝ) (z : ℂ) : Prop :=
  M.μ.real {ω | (n : ℝ) ^ ε * comparisonErrorAt M Cm g z <
    ‖mn M.B M.A z (M.Z ω) - mdet M.B M.A z‖} ≤ (n : ℝ) ^ (-D)

end AnisotropicLocalLaws
