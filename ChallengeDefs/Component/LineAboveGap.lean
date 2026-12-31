import Mathlib
import ChallengeDefs.Dyson.ImaginaryPartCriterion
import ChallengeDefs.Dyson.RealBranch

/-! Definitions copied from `AnisotropicLocalLaws.Component.LineAboveGap` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Set Topology

open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section Line

variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ} {F : Measure ℝ}

/-- `y = p/n`. -/
noncomputable def yr (p n : Type*) [Fintype p] [Fintype n] : ℝ :=
  (Fintype.card p : ℝ) / Fintype.card n

/-- `m(E) = y ∫ (t - E)⁻¹ F(dt)`, the real value of `m` at a point off the support. -/
noncomputable def mReal (p n : Type*) [Fintype p] [Fintype n] (F : Measure ℝ) (E : ℝ) : ℝ :=
  yr p n * stj F E

variable [Nonempty p] [Nonempty n]

/-- `h(z) = z - φ(m(z))`. -/
noncomputable def hdet (B : Matrix p p ℝ) (A : Matrix n n ℝ) (z : ℂ) : ℂ := z - phi A (mdet B A z)

end Line

end AnisotropicLocalLaws
