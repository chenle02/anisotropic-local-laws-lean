import Mathlib
import ChallengeDefs.LinearAlgebra.ProjectedWard

/-! Definitions copied from `AnisotropicLocalLaws.LinearAlgebra.PencilEnergy` by `scripts/comparator/generate.py`. -/

open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

/-- Squared Euclidean energy, not the default norm on a function space. -/
noncomputable def vectorEnergy {ι : Type*} [Fintype ι] (v : ι → ℂ) : ℝ :=
  ∑ i, ‖v i‖ ^ 2

end AnisotropicLocalLaws
