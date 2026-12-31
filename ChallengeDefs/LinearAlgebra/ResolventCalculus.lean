import Mathlib
import ChallengeDefs.LinearAlgebra.CovarianceContraction
import ChallengeDefs.LinearAlgebra.PencilEnergy

/-! Definitions copied from `AnisotropicLocalLaws.LinearAlgebra.ResolventCalculus` by `scripts/comparator/generate.py`. -/

open scoped Matrix Matrix.Norms.L2Operator

namespace AnisotropicLocalLaws

/-- Absolute replacement, not an increment of the selected entry. -/
def replaceRealEntry {p n : Type*} [DecidableEq p] [DecidableEq n]
    (X : Matrix n p ℝ) (i : n) (mu : p) (h : ℝ) : Matrix n p ℝ :=
  X + (h - X i mu) • Matrix.single i mu 1

end AnisotropicLocalLaws
