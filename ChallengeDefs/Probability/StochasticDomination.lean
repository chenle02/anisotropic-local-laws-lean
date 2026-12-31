import Mathlib

/-! Definitions copied from `AnisotropicLocalLaws.Probability.StochasticDomination` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Finset

open scoped BigOperators ENNReal

namespace AnisotropicLocalLaws

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}

/-- Stochastic domination `ξ ≺ ζ`, uniformly over the labels. -/
def SDom (μ : ∀ n, Measure (Ω n)) {U : ℕ → Type*} (ξ ζ : ∀ n, U n → Ω n → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ D : ℝ, 0 < D → ∀ᶠ n : ℕ in atTop, ∀ u : U n,
    (μ n).real {ω | (n : ℝ) ^ ε * ζ n u ω < ξ n u ω} ≤ (n : ℝ) ^ (-D)

/-- `ξ = O_≺(ζ)` for complex families. -/
def ODom (μ : ∀ n, Measure (Ω n)) {U : ℕ → Type*} (ξ : ∀ n, U n → Ω n → ℂ)
    (ζ : ∀ n, U n → Ω n → ℝ) : Prop :=
  SDom μ (fun n u ω => ‖ξ n u ω‖) ζ

/-- Weak operator stochastic domination, uniform over deterministic real vectors. -/
def ODomMat (μ : ∀ n, Measure (Ω n)) {U : ℕ → Type*} {I : ℕ → Type*} [∀ n, Fintype (I n)]
    (K : ∀ n, U n → Ω n → Matrix (I n) (I n) ℂ) (ζ : ∀ n, U n → Ω n → ℝ) : Prop :=
  SDom μ (U := fun n => U n × (I n → ℝ) × (I n → ℝ))
    (fun n u ω => ‖(fun a => (u.2.1 a : ℂ)) ⬝ᵥ (K n u.1 ω).mulVec (fun a => (u.2.2 a : ℂ))‖)
    (fun n u ω => ζ n u.1 ω * (√(∑ a, u.2.1 a ^ 2) * √(∑ a, u.2.2 a ^ 2)))

/-- Domination between deterministic families: `a ≤ n^ε b` for large `n`, uniformly. -/
def DDom {U : ℕ → Type*} (a b : ∀ n, U n → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ u : U n, a n u ≤ (n : ℝ) ^ ε * b n u

/-- The event family holds with high probability: its failure probability
is eventually at most `n^(-D)` for every `D > 0`. -/
def WHP (μ : ∀ n, Measure (Ω n)) (Ξ : ∀ n, Set (Ω n)) : Prop :=
  ∀ D : ℝ, 0 < D → ∀ᶠ n : ℕ in atTop, (μ n).real (Ξ n)ᶜ ≤ (n : ℝ) ^ (-D)

section Rules

variable {U : ℕ → Type*} {ξ ζ ξ' ζ' θ : ∀ n, U n → Ω n → ℝ}

variable [∀ n, IsProbabilityMeasure (μ n)]

/-- The normalized even moment `(E ‖Y‖^(2e))^(1/(2e))`. -/
noncomputable def momNorm {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Y : Ω → ℂ) (e : ℕ) : ℝ :=
  (∫ ω, ‖Y ω‖ ^ (2 * e) ∂μ) ^ (((2 * e : ℕ) : ℝ)⁻¹)

end Rules

end AnisotropicLocalLaws
