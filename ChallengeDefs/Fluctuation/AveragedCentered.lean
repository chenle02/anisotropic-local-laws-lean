import Mathlib
import ChallengeDefs.Fluctuation.AveragedSites

/-! Definitions copied from `AnisotropicLocalLaws.Fluctuation.AveragedCentered` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Finset ProbabilityTheory

open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section Stoch

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {U : ℕ → Type*} {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {z : ∀ n, U n → ℂ} {PiD : ∀ n, U n → Matrix (Ix p n) (Ix p n) ℂ}
  {im_m φ : ∀ n, U n → ℝ} {K : ℝ} {χ : ℕ → ℝ} {C4 cχ KL : ℝ}

/-- `Φ_φ = (1+φ)³ (χ + ϱ_φ)`. -/
noncomputable def PhiT (z : ∀ n, U n → ℂ) (im_m φ : ∀ n, U n → ℝ) (χ : ℕ → ℝ) (n : ℕ) (u : U n) : ℝ :=
  (1 + φ n u) ^ 3 * (χ n + rr z im_m φ n u)

variable [∀ n, IsProbabilityMeasure (μ n)]

end Stoch

end AnisotropicLocalLaws
