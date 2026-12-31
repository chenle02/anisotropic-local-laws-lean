import Mathlib
import ChallengeDefs.Component.BulkLowerBound
import ChallengeDefs.Dyson.SupportDecomposition
import ChallengeDefs.Edge.DensityFromImaginaryPart
import ChallengeDefs.Stability.Segments
import ChallengeDefs.Stieltjes.ClassicalLocation

/-! Definitions copied from `AnisotropicLocalLaws.Edge.SignedModel` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Set Finset

open scoped Matrix Matrix.Norms.L2Operator Topology BigOperators

namespace AnisotropicLocalLaws

/-- A diagonal matrix with equally many entries equal to one and minus one. -/
def signedA (k : ℕ) : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ :=
  Matrix.diagonal (Sum.elim (fun _ => 1) (fun _ => -1))

end AnisotropicLocalLaws
