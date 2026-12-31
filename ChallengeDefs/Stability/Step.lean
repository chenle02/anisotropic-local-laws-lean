import Mathlib
import ChallengeDefs.Stability.Remarks

/-! Definitions copied from `AnisotropicLocalLaws.Stability.Step` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Set Topology

open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

/-- A residual threshold for one-step stability within the fixed perturbation radius. -/
noncomputable def stabStepEps (τ₀ T ϑ cD : ℝ) : ℝ :=
  min (descEps τ₀ T ϑ cD) (min 1 (descLam τ₀ ϑ cD / (2 * max 1 (4 / cD))))

end AnisotropicLocalLaws
