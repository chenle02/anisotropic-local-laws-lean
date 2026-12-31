import Mathlib
import ChallengeDefs.Fluctuation.AveragedCentered

/-! Definitions copied from `AnisotropicLocalLaws.Fluctuation.Averaged` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Finset

open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section Stoch

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {U : ℕ → Type*} {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {z : ∀ n, U n → ℂ} {PiD : ∀ n, U n → Matrix (Ix p n) (Ix p n) ℂ}
  {im_m φ : ∀ n, U n → ℝ} {K : ℝ} {χ : ℕ → ℝ} {C4 cχ KL : ℝ}

/-- `n⁻¹ Tr(F Υ)`. -/
noncomputable def TupsT (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (A : ∀ n, Matrix (Fin n) (Fin n) ℝ) (z : ∀ n, U n → ℂ)
    (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ) (n : ℕ) (w : Wx U p n) (ω : Ω n) : ℂ :=
  ninv (Fin n) * Matrix.trace (w.2.1 * Ups (B n) (A n) (z n w.1) (Z n ω))

variable [∀ n, IsProbabilityMeasure (μ n)]

end Stoch

end AnisotropicLocalLaws
