import Mathlib
import ChallengeDefs.Fluctuation.AveragedFunctions

/-! Definitions copied from `AnisotropicLocalLaws.Fluctuation.AveragedSites` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Finset

open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section Stoch

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {U : ℕ → Type*} {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {z : ∀ n, U n → ℂ} {PiD : ∀ n, U n → Matrix (Ix p n) (Ix p n) ℂ}
  {im_m φ : ∀ n, U n → ℝ} {K : ℝ} {χ : ℕ → ℝ} {C4 cχ KL : ℝ}

/-- `ϱ = √(ϱ²)`. -/
noncomputable def rr (z : ∀ n, U n → ℂ) (im_m φ : ∀ n, U n → ℝ) (n : ℕ) (u : U n) : ℝ :=
  √(rho2 z im_m φ n u)

variable [∀ n, IsProbabilityMeasure (μ n)]

end Stoch

end AnisotropicLocalLaws
