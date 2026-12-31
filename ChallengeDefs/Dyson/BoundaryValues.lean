import Mathlib
import ChallengeDefs.Component.LineAboveGap
import ChallengeDefs.Eigenvalues.AtomInput

/-! Definitions copied from `AnisotropicLocalLaws.Dyson.BoundaryValues` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Set Topology

open scoped Matrix Matrix.Norms.L2Operator BigOperators

noncomputable section

namespace AnisotropicLocalLaws

variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ}

/-- Eigenvalues of B whose multiplicity is at least the rank of A. -/
def excSet (B : Matrix p p ℝ) (A : Matrix n n ℝ) : Set ℝ :=
  {E | E ∈ spectrum ℝ B ∧ A.rank ≤ kerDim B E}

/-- The value selected by `limUnder` for the vertical approach of m at E. -/
def mBdry (B : Matrix p p ℝ) (A : Matrix n n ℝ) (E : ℝ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) fun η : ℝ => mdet B A ((E : ℂ) + (η : ℂ) * Complex.I)

/-- The value selected by `limUnder` for the vertical approach of h at E. -/
def hBdry (B : Matrix p p ℝ) (A : Matrix n n ℝ) (E : ℝ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) fun η : ℝ => hdet B A ((E : ℂ) + (η : ℂ) * Complex.I)

/-- The boundary density `ρ(E) = (n/(πp)) Im m(E + i0)`. -/
def rhoDet (B : Matrix p p ℝ) (A : Matrix n n ℝ) (E : ℝ) : ℝ :=
  (Fintype.card n : ℝ) / (Real.pi * Fintype.card p) * (mBdry B A E).im

variable [Nonempty p] [Nonempty n]

end AnisotropicLocalLaws

end
