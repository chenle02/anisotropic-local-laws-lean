import Mathlib
import ChallengeDefs.Eigenvalues.Counting

/-! Definitions copied from `AnisotropicLocalLaws.Eigenvalues.OrderedEigenvalues` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Set Topology

open AnisotropicLocalLaws.StieltjesTransform (stieltjes)

open AnisotropicLocalLaws.EmpiricalMeasure (empiricalMeasure)

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace AnisotropicLocalLaws

section Order

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}

/-- The j-th largest eigenvalue for `1 ≤ j ≤ p`, using position j - 1 of the decreasing list.
The value is zero when j - 1 is outside the list. -/
noncomputable def ordEig (hH : H.IsHermitian) (j : ℕ) : ℝ :=
  if h : j - 1 < Fintype.card ι then hH.eigenvalues₀ ⟨j - 1, h⟩ else 0

end Order

end AnisotropicLocalLaws
