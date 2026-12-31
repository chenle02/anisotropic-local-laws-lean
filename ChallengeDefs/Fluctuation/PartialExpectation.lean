import Mathlib
import ChallengeDefs.LocalLaw.BulkDomain

/-! Definitions copied from `AnisotropicLocalLaws.Fluctuation.PartialExpectation` by `scripts/comparator/generate.py`. -/

open MeasureTheory ProbabilityTheory Filter Finset

open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u v

namespace AnisotropicLocalLaws

section One

variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {Ω : Type*} [MeasurableSpace Ω]

section Defs

variable (P : Measure Ω) (B : Matrix p p ℝ) (A : Matrix n n ℝ) (z : ℂ) (Z : Ω → Matrix n p ℝ)

/-- The remainder `E[z_{μi} J_{ab}] - κ₂(z_{μi}) E[∂_{μi} J_{ab}]`,
with the derivative evaluated at the current entry value. -/
noncomputable def remTwo (m : n) (i : p) (a b : Idx p n) : ℂ :=
  (∫ ω, (Z ω m i : ℂ) * Jmat B A z (Z ω) a b ∂P) -
    ((CumulantRecursion.cumulant 2 (fun ω => Z ω m i) P : ℝ) : ℂ) *
      ∫ ω, deriv (fun t : ℝ => Jmat B A z (replaceRealEntry (Z ω) m i t) a b) (Z ω m i) ∂P

/-- The sum over first-block indices of the second-cumulant remainders
for the terms `z_{μi} J_{ib}`. -/
noncomputable def remRow2 (m : n) (b : Idx p n) : ℂ :=
  ∑ i : p, remTwo P B A z Z m i (lab1 i) b

/-- The sum over second-block indices of the second-cumulant remainders
for the terms `z_{μi} J_{μb}`. -/
noncomputable def remRow1 (i : p) (b : Idx p n) : ℂ :=
  ∑ m : n, remTwo P B A z Z m i (lab2 m) b

end Defs

variable {P : Measure Ω} {B : Matrix p p ℝ} {A : Matrix n n ℝ} {z : ℂ} {Z : Ω → Matrix n p ℝ}

end One

end AnisotropicLocalLaws
