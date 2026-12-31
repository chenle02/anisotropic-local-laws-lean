import Mathlib
import ChallengeDefs.Fluctuation.AlmostSureEntries
import ChallengeDefs.Fluctuation.AnisotropicTerms
import ChallengeDefs.Fluctuation.StochasticEstimate

/-! Definitions copied from `AnisotropicLocalLaws.Fluctuation.AlmostSureVersions` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Finset ProbabilityTheory

open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u v

namespace AnisotropicLocalLaws

section Versions

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {U : ℕ → Type*} {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ}
  {Z Z' : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {z : ∀ n, U n → ℂ} {PiD : ∀ n, U n → Matrix (Ix p n) (Ix p n) ℂ}
  {im_m φ : ∀ n, U n → ℝ} {K : ℝ} {χ : ℕ → ℝ} {C4 cχ KL : ℝ}

/-- Resolvent comparison, almost surely bounded entries, a bound on `L₀`, and
eventual bounds on the energy scale, support scale, and spectral height. -/
structure QAssAS (μ : ∀ n, Measure (Ω n)) (p : ℕ → ℕ)
    (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (A : ∀ n, Matrix (Fin n) (Fin n) ℝ)
    (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ) (z : ∀ n, U n → ℂ)
    (PiD : ∀ n, U n → Matrix (Ix p n) (Ix p n) ℂ) (im_m φ : ∀ n, U n → ℝ)
    (K : ℝ) (χ : ℕ → ℝ) (C4 cχ KL : ℝ) : Prop where
  std : Standing μ p B A Z z PiD im_m φ K
  ent : EntriesAS μ p Z χ C4 cχ
  one_le_KL : 1 ≤ KL
  norm_L0 : ∀ n u, ‖(L0 (B n) (A n) (z n u) : Matrix (Ix p n) (Ix p n) ℂ)‖ ≤ KL
  rho_le : ∀ᶠ n : ℕ in atTop, ∀ u, rho2 z im_m φ n u ≤ 1
  small : ∀ᶠ n : ℕ in atTop, ∀ u, (1 + φ n u) * χ n ≤ (n : ℝ) ^ (-cχ)
  eta : ∀ᶠ n : ℕ in atTop, ∀ u, (n : ℝ)⁻¹ ≤ (z n u).im

variable [∀ n, IsProbabilityMeasure (μ n)]

end Versions

end AnisotropicLocalLaws
