import Mathlib
import ChallengeDefs.Fluctuation.Remainder

/-! Definitions copied from `AnisotropicLocalLaws.Fluctuation.AveragedFunctions` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Finset ProbabilityTheory

open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section Fam

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {U : ℕ → Type*} {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {z : ∀ n, U n → ℂ} {PiD : ∀ n, U n → Matrix (Ix p n) (Ix p n) ℂ}
  {im_m φ : ∀ n, U n → ℝ} {K : ℝ} {χ : ℕ → ℝ} {C4 cχ KL : ℝ}

/-- The index of the averaged bound: the spectral parameter and `F` with `‖F‖ ≤ 1`. -/
abbrev Wx (U : ℕ → Type*) (p : ℕ → ℕ) (n : ℕ) := U n × MBall p n

variable [∀ n, IsProbabilityMeasure (μ n)]

end Fam

end AnisotropicLocalLaws
