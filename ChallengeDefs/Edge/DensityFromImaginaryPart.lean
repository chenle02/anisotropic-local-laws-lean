import Mathlib
import ChallengeDefs.Component.RegularBulk
import ChallengeDefs.Dyson.BoundaryValues

/-! Definitions copied from `AnisotropicLocalLaws.Edge.DensityFromImaginaryPart` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Set

open scoped Matrix Matrix.Norms.L2Operator Topology

namespace AnisotropicLocalLaws

/-- A density lower bound depending on the boundary imaginary part,
the matrix norm bounds, and the energy bound. -/
noncomputable def gapDensityLow (ω τ τ₀ : ℝ) : ℝ :=
  τ₀ / Real.pi * imhLow (ω / 2) τ τ₀

end AnisotropicLocalLaws
