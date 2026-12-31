import Mathlib
import ChallengeDefs.Examples.HeavyEntry

/-! Definitions copied from `AnisotropicLocalLaws.Examples.StudentKernel` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Set

open scoped Topology

namespace AnisotropicLocalLaws

/-- The Student kernel `(1 + x²/(ν - 2))^(-(ν + 1)/2)`. -/
noncomputable def studentKernel (ν x : ℝ) : ℝ :=
  (1 + x ^ 2 / (ν - 2)) ^ (-(ν + 1) / 2)

/-- The integral of the Student kernel over the positive half-line. -/
noncomputable def studentMass (ν : ℝ) : ℝ := ∫ x in Ioi 0, studentKernel ν x

end AnisotropicLocalLaws
