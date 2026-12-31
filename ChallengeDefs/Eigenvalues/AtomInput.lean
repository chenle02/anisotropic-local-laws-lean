import Mathlib
import ChallengeDefs.Eigenvalues.CompressedCovariance

/-! Definitions copied from `AnisotropicLocalLaws.Eigenvalues.AtomInput` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Set

open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ}

/-- `k_B(E) = dim ker(B - E I)`. -/
noncomputable def kerDim (B : Matrix p p ℝ) (E : ℝ) : ℕ :=
  Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (B - E • 1)))

end AnisotropicLocalLaws
