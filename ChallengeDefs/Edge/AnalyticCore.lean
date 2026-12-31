import Mathlib

/-! Definitions copied from `AnisotropicLocalLaws.Edge.AnalyticCore` by `scripts/comparator/generate.py`. -/

open Metric Set

open scoped ComplexConjugate Topology

namespace AnisotropicLocalLaws

/-- A constant for Cauchy estimates through the third derivative. -/
noncomputable def edgeKgen (K0 r1 : ℝ) : ℝ := 6 * K0 * (2 / r1) ^ 3

/-- `r_* = min(r₁/4, τ/(2K))`. -/
noncomputable def edgeRs (K0 r1 τ : ℝ) : ℝ := min (r1 / 4) (τ / (2 * edgeKgen K0 r1))

end AnisotropicLocalLaws
