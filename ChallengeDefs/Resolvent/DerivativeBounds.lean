import Mathlib
import ChallengeDefs.Resolvent.ProductBounds

/-! Definitions copied from `AnisotropicLocalLaws.Resolvent.DerivativeBounds` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter

open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section StandingBounds

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {U : ℕ → Type*} {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {z : ∀ n, U n → ℂ} {PiD : ∀ n, U n → Matrix (Ix p n) (Ix p n) ℂ}
  {im_m φ : ∀ n, U n → ℝ} {K : ℝ} [∀ n, IsProbabilityMeasure (μ n)]

/-- Spectral parameter, two vectors, and an entry `(μ, i)`. -/
abbrev Standing.Dx (U : ℕ → Type*) (p : ℕ → ℕ) (n : ℕ) :=
  U n × (Ball p n × Ball p n) × (Fin n × Fin (p n))

end StandingBounds

end AnisotropicLocalLaws
