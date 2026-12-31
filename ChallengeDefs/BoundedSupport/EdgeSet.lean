import Mathlib
import ChallengeDefs.Component.RegularBulk
import ChallengeDefs.Dyson.SupportDecomposition
import ChallengeDefs.LocalLaw.ExteriorAnisotropic

/-! Definitions copied from `AnisotropicLocalLaws.BoundedSupport.EdgeSet` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Set

open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section Matrix

variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ}

/-- The endpoints of the interval components of the deterministic support. -/
def detEdges (B : Matrix p p ℝ) (A : Matrix n n ℝ) : Set ℝ :=
  Set.range (endPt (detL B A) (detR B A))

variable [Nonempty p] [Nonempty n]

end Matrix

end AnisotropicLocalLaws
