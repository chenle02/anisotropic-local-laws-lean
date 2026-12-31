import Mathlib
import ChallengeDefs.BoundedSupport.EdgeLaw
import ChallengeDefs.Truncation.Matrix

/-! Definitions copied from `AnisotropicLocalLaws.BoundedSupport.EdgeLawEntries` by `scripts/comparator/generate.py`. -/

open MeasureTheory ProbabilityTheory Filter Metric Set

open scoped Matrix Matrix.Norms.L2Operator BigOperators Topology

namespace AnisotropicLocalLaws

section Law

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χ : ℕ → ℝ} {C4 cχ : ℝ}

open Classical in
/-- The size of `Im m` near the edge: `√(κ + η)` for `E ∈ supp F`, `η/√(κ + η)` otherwise. -/
noncomputable def edgeX (F : Measure ℝ) (e : ℝ) (z : ℂ) : ℝ :=
  if z.re ∈ F.support then √(|z.re - e| + z.im) else z.im / √(|z.re - e| + z.im)

end Law

end AnisotropicLocalLaws
