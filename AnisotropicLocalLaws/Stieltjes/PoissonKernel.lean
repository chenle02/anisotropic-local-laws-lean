import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Probability.Distributions.Cauchy
import AnisotropicLocalLaws.Probability.ThreePointLaw

/-! # The real Poisson kernel

`poisson` defines the real kernel `eta / (π (x² + eta²))`.
For positive height it is the usual Poisson kernel of the upper half-plane.
-/

open MeasureTheory Set
open scoped Real

namespace AnisotropicLocalLaws

noncomputable def poisson (eta x : ℝ) : ℝ :=
  eta / (Real.pi * (x^2 + eta^2))

end AnisotropicLocalLaws
