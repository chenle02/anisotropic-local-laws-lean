import Mathlib
import ChallengeDefs.Resolvent.Identities

/-! Definitions copied from `AnisotropicLocalLaws.Resolvent.Ward` by `scripts/comparator/generate.py`. -/

open scoped Matrix Matrix.Norms.L2Operator BigOperators ComplexOrder

namespace AnisotropicLocalLaws

variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]

/-- A real vector seen as a complex one. -/
abbrev rv {k : Type*} (u : k → ℝ) : k → ℂ := fun a => (u a : ℂ)

/-- The auxiliary inverse embedded in the lower two blocks, with zero physical block. -/
def D0 (A : Matrix n n ℝ) : Matrix (Idx p n) (Idx p n) ℂ :=
  Matrix.fromBlocks 0 0 0 (auxiliaryBlockInverse (A.map Complex.ofReal))

/-- The Schur factor column `[I; A*Z; -Z]` for real matrix data. -/
def Wmat (A : Matrix n n ℝ) (Z : Matrix n p ℝ) : Matrix (Idx p n) p ℂ :=
  schurFactorCol (A.map Complex.ofReal) (Z.map Complex.ofReal)

/-- `G = (ZᵀAZ + B - z)⁻¹`. -/
noncomputable def Gres (B : Matrix p p ℝ) (A : Matrix n n ℝ) (z : ℂ) (Z : Matrix n p ℝ) :
    Matrix p p ℂ :=
  (physicalShift (B.map Complex.ofReal) (A.map Complex.ofReal) (Z.map Complex.ofReal) z)⁻¹

end AnisotropicLocalLaws
