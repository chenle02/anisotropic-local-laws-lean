import Mathlib
import ChallengeDefs.Dyson.ImaginaryPartCriterion
import ChallengeDefs.Edge.NearEdge

/-! Definitions copied from `AnisotropicLocalLaws.Edge.SupportNearEdge` by `scripts/comparator/generate.py`. -/

open Metric Set MeasureTheory Filter

open scoped Matrix Matrix.Norms.L2Operator BigOperators Topology ComplexConjugate

namespace AnisotropicLocalLaws

open Density (stieltjes)

section Matrix

variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ} {τ₀ τ e he : ℝ} {F : Measure ℝ}

/-- `F` is the probability measure with `m(z) = y ∫ (t - z)⁻¹ F(dt)`, `y = p/n`. -/
structure IsSpecMeasure (B : Matrix p p ℝ) (A : Matrix n n ℝ) (F : Measure ℝ) : Prop where
  prob : IsProbabilityMeasure F
  rep : ∀ z : ℂ, 0 < z.im →
    mdet B A z = (((Fintype.card p : ℝ) / Fintype.card n : ℝ) : ℂ) * stieltjes F z

end Matrix

end AnisotropicLocalLaws
