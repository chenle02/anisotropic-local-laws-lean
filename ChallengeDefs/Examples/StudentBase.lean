import Mathlib
import ChallengeDefs.Examples.StudentKernel

/-! Definitions copied from `AnisotropicLocalLaws.Examples.StudentBase` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Set

open scoped ENNReal Topology

namespace AnisotropicLocalLaws

/-- The positive half-kernel measure scaled by the inverse normalizing mass. -/
noncomputable def studentHalf (ν : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (studentMass ν))⁻¹ •
    (volume.restrict (Ioi 0)).withDensity (fun x => ENNReal.ofReal (studentKernel ν x))

/-- The average of the positive half-kernel measure and its reflection. -/
noncomputable def studentBase (ν : ℝ) : Measure ℝ :=
  (2⁻¹ : ℝ≥0∞) • (studentHalf ν + (studentHalf ν).map (fun x => -x))

end AnisotropicLocalLaws
