import Mathlib
import ChallengeDefs.Dyson.RealBranch
import ChallengeDefs.Dyson.SupportData
import ChallengeDefs.Edge.SupportNearEdge

/-! Definitions copied from `AnisotropicLocalLaws.Eigenvalues.AuxiliarySupport` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Set Topology

open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section Matrices

variable {κ p n : Type*} [Fintype κ] [Fintype p] [Fintype n] [DecidableEq κ] [DecidableEq p]
  [DecidableEq n]

/-- `λ₀ = τ₀ θ₀² / 20`. -/
noncomputable def covLam (τ₀ θ₀ : ℝ) : ℝ := τ₀ * θ₀ ^ 2 / 20

variable {U : Matrix n κ ℝ} {P : Matrix p p ℝ}

end Matrices

end AnisotropicLocalLaws
