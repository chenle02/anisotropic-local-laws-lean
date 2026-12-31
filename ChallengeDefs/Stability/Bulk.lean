import Mathlib
import ChallengeDefs.Component.BulkLowerBound
import ChallengeDefs.LocalLaw.ExteriorAnisotropic
import ChallengeDefs.Stability.Grid

/-! Definitions copied from `AnisotropicLocalLaws.Stability.Bulk` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Set Topology

open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

/-- The bulk stability constant `max(1, 4 / cDbulk ω τ τ₀)`. -/
noncomputable def bulkC0 (ω τ τ₀ : ℝ) : ℝ := max 1 (4 / cDbulk ω τ τ₀)

end AnisotropicLocalLaws
