import Mathlib
import ChallengeDefs.Fluctuation.LinearBound
import ChallengeDefs.Probability.HigherCumulants

/-! Definitions copied from `AnisotropicLocalLaws.Fluctuation.SiteGamma` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter

open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section Stoch

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {U : ℕ → Type*} {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {z : ∀ n, U n → ℂ} {PiD : ∀ n, U n → Matrix (Ix p n) (Ix p n) ℂ}
  {im_m φ : ∀ n, U n → ℝ} {K : ℝ}

/-- `(z, (x, y), F)`. -/
abbrev Vx (U : ℕ → Type*) (p : ℕ → ℕ) (n : ℕ) := U n × (Ball p n × Ball p n) × MBall p n

/-- The sites `(μ, i)`. -/
abbrev Sx (p : ℕ → ℕ) (n : ℕ) := Fin n × Fin (p n)

section Defs

variable (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ) (A : ∀ n, Matrix (Fin n) (Fin n) ℝ)
  (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ) (z : ∀ n, U n → ℂ)

noncomputable def Qxy (n : ℕ) (v : Vx U p n) (ω : Ω n) : ℂ :=
  v.2.1.1.1 ⬝ᵥ (Qmat (B n) (A n) (z n v.1) v.2.2.1 (Z n ω) *ᵥ v.2.1.2.1)

end Defs

variable [∀ n, IsProbabilityMeasure (μ n)]

end Stoch

end AnisotropicLocalLaws
