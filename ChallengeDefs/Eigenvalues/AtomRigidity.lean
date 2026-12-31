import Mathlib
import ChallengeDefs.Resolvent.PerturbedDyson

/-! Definitions copied from `AnisotropicLocalLaws.Eigenvalues.AtomRigidity` by `scripts/comparator/generate.py`. -/

open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

variable {p n ι : Type*} [Fintype p] [Fintype n] [Fintype ι] [DecidableEq p] [DecidableEq n]
  [DecidableEq ι]

/-- The atom isolation radius `min{τs/2, τ₀τsλ₀/(2(1 + C₁²))}`. -/
noncomputable def atomGapConst (τ₀ τs lam₀ C₁ : ℝ) : ℝ :=
  min (τs / 2) (τ₀ * τs * lam₀ / (2 * (1 + C₁ ^ 2)))

end AnisotropicLocalLaws
