import Mathlib
import ChallengeDefs.Examples.StudentBase

/-! Definitions copied from `AnisotropicLocalLaws.Examples.StudentScale` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Set

open scoped ENNReal Topology

namespace AnisotropicLocalLaws

/-- The square root of the second moment of the symmetric Student kernel measure. -/
noncomputable def studentScale (ν : ℝ) : ℝ := √(∫ x, x ^ 2 ∂(studentBase ν))

/-- The image of the symmetric Student kernel measure under division by `studentScale ν`. -/
noncomputable def studentLaw (ν : ℝ) : Measure ℝ :=
  (studentBase ν).map (fun x => x / studentScale ν)

end AnisotropicLocalLaws
