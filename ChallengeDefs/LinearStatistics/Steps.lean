import Mathlib
import ChallengeDefs.Component.RegularBulk
import ChallengeDefs.Eigenvalues.AtomInput
import ChallengeDefs.Eigenvalues.OutsideLocation
import ChallengeDefs.LinearStatistics.TestFunctions

/-! Definitions copied from `AnisotropicLocalLaws.LinearStatistics.Steps` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Set Topology Metric

open scoped Matrix BigOperators

namespace AnisotropicLocalLaws

open Classical in
/-- The eigenvalues `λ_1, …, λ_p` of a real symmetric matrix, with multiplicity (the order plays no
role); `0` if the matrix is not symmetric. -/
noncomputable def lssEig {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) : Fin p → ℝ :=
  if h : (cx M).IsHermitian then h.eigenvalues else 0

end AnisotropicLocalLaws
