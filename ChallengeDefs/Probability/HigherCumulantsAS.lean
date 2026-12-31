import Mathlib
import ChallengeDefs.Stability.Segments

/-! Definitions copied from `AnisotropicLocalLaws.Probability.HigherCumulantsAS` by `scripts/comparator/generate.py`. -/

open MeasureTheory ProbabilityTheory Filter Finset

open scoped BigOperators

namespace AnisotropicLocalLaws

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {U : ℕ → Type*}

/-- `SiteData` with the polynomial bound on the common undifferentiated factor assumed almost
surely, for each label. -/
structure SiteDataAS {St : ℕ → Type*} [∀ n, Fintype (St n)]
    (μ : ∀ n, Measure (Ω n)) (c : ∀ n, U n → ℝ) (dA dY : ∀ n, U n → St n → ℕ → Ω n → ℝ)
    (Yabs : ∀ n, U n → Ω n → ℝ) (C : ℝ) : Prop where
  C_nonneg : 0 ≤ C
  c_nonneg : ∀ n u, 0 ≤ c n u
  c_le : ∀ n u, c n u ≤ 1
  card : ∀ᶠ n : ℕ in atTop, (Fintype.card (St n) : ℝ) ≤ (n : ℝ) ^ C
  dA_nonneg : ∀ n u s r ω, 0 ≤ dA n u s r ω
  dY_nonneg : ∀ n u s l ω, 0 ≤ dY n u s l ω
  dA_meas : ∀ n u s r, AEStronglyMeasurable (dA n u s r) (μ n)
  dY_meas : ∀ n u s l, AEStronglyMeasurable (dY n u s l) (μ n)
  Y_meas : ∀ n u, AEStronglyMeasurable (Yabs n u) (μ n)
  Y_nonneg : ∀ n u ω, 0 ≤ Yabs n u ω
  dY_zero : ∀ n u s ω, dY n u s 0 ω = Yabs n u ω
  Y_le : ∀ᶠ n : ℕ in atTop, ∀ u, ∀ᵐ ω ∂(μ n), Yabs n u ω ≤ (n : ℝ) ^ C

variable {St : ℕ → Type*} [∀ n, Fintype (St n)] {c : ∀ n, U n → ℝ}
  {dA dY : ∀ n, U n → St n → ℕ → Ω n → ℝ} {Yabs : ∀ n, U n → Ω n → ℝ} {C : ℝ}

variable {φ α β γ₀ γ₁ γ₂ : ∀ n, U n → ℝ}

variable [∀ n, IsProbabilityMeasure (μ n)]

end AnisotropicLocalLaws
