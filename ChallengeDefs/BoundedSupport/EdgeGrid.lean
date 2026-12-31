import Mathlib
import ChallengeDefs.Stability.Segments

/-! Definitions copied from `AnisotropicLocalLaws.BoundedSupport.EdgeGrid` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Finset

open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

/-- `g(z) = √(κ + η)`, `κ = |E - e|`. -/
noncomputable def gEdge (e : ℕ → ℝ) (n : ℕ) (w : ℂ) : ℝ := √(|w.re - e n| + w.im)

end AnisotropicLocalLaws
