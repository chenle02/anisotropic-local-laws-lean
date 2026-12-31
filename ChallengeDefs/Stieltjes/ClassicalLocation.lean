import Mathlib
import ChallengeDefs.Dyson.LimitingMeasure

/-! Definitions copied from `AnisotropicLocalLaws.Stieltjes.ClassicalLocation` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Set Topology

namespace AnisotropicLocalLaws

/-- **The classical location** `γ_j = sup{x : pF([x,∞)) ≥ j - 1/2}`. -/
noncomputable def classLoc (F : Measure ℝ) (p j : ℕ) : ℝ :=
  sSup {x : ℝ | (j : ℝ) - 1 / 2 ≤ p * F.real (Ici x)}

variable {F : Measure ℝ} [IsProbabilityMeasure F] {p j : ℕ} {R : ℝ}

end AnisotropicLocalLaws
