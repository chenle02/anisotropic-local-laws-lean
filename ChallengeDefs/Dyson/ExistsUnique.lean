import Mathlib
import ChallengeDefs.Resolvent.PerturbedDyson
import ChallengeDefs.Stieltjes.Density

/-! Definitions copied from `AnisotropicLocalLaws.Dyson.ExistsUnique` by `scripts/comparator/generate.py`. -/

open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]

/-- `m(z)`: the solution of the scalar system (`0` where there is none). -/
noncomputable def mdet (B : Matrix p p ℝ) (A : Matrix n n ℝ) (z : ℂ) : ℂ :=
  open Classical in if h : ∃ m, SolvesDyson B A z m then h.choose else 0

variable [Nonempty p] [Nonempty n] {B : Matrix p p ℝ} {A : Matrix n n ℝ} {z : ℂ}

end AnisotropicLocalLaws
