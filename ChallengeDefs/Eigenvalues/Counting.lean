import Mathlib
import ChallengeDefs.Edge.EdgeBounds
import ChallengeDefs.Stieltjes.ClassicalLocation

/-! Definitions copied from `AnisotropicLocalLaws.Eigenvalues.Counting` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Set Topology

open AnisotropicLocalLaws.StieltjesTransform (stieltjes)

open AnisotropicLocalLaws.EmpiricalMeasure (empiricalMeasure)

open scoped Matrix Matrix.Norms.L2Operator

namespace AnisotropicLocalLaws

/-- `𝔑(E) = #{j : λ_j ≥ E}`. -/
noncomputable def eigCount {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (E : ℝ) : ℕ := (Finset.univ.filter fun j => E ≤ hH.eigenvalues j).card

end AnisotropicLocalLaws
