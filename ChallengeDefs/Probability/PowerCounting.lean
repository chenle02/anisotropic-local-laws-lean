import Mathlib
import ChallengeDefs.LinearAlgebra.ResolventCalculus
import ChallengeDefs.Probability.CumulantRecursion

/-! Definitions copied from `AnisotropicLocalLaws.Probability.PowerCounting` by `scripts/comparator/generate.py`. -/

open scoped BigOperators Matrix Matrix.Norms.L2Operator

open Finset Matrix MeasureTheory ProbabilityTheory

namespace AnisotropicLocalLaws.PowerCounting

open AnisotropicLocalLaws

open AnisotropicLocalLaws.CumulantRecursion

section Constants

/-- The scalar cumulant-expansion constant `(K + 2)² 2^(K + 1)`. -/
noncomputable def hkrConst (K : ℕ) : ℝ := ((K : ℝ) + 2) ^ 2 * 2 ^ (K + 1)

/-- The explicit constant of the moment-cumulant induction. -/
noncomputable def cumConst (Km : ℝ) : ℕ → ℝ
  | 0 => 0
  | r + 1 => cumConst Km r + Km + 2 ^ r * (cumConst Km r * Km)

end Constants

end AnisotropicLocalLaws.PowerCounting
