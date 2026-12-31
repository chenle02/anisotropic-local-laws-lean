import Mathlib
import ChallengeDefs.Eigenvalues.AtomInput

/-! Definitions copied from `AnisotropicLocalLaws.Eigenvalues.NearAtoms` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Set

open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u v

namespace AnisotropicLocalLaws

/-- The normalized rank excess parameter `τ₀³ τs²`. -/
noncomputable def rigTheta (τ₀ τs : ℝ) : ℝ := τ₀ ^ 3 * τs ^ 2

/-- The atom isolation radius `min{τs/2, τ₀τsλ₀/(2(1 + C₁²))}`, where
`λ₀ = covLam τ₀ (rigTheta τ₀ τs)` and `C₁ = covCZ τ₀ + 1`. -/
noncomputable def rigGap (τ₀ τs : ℝ) : ℝ :=
  atomGapConst τ₀ τs (covLam τ₀ (rigTheta τ₀ τs)) (covCZ τ₀ + 1)

end AnisotropicLocalLaws
