import Mathlib
import ChallengeDefs.Resolvent.ModelBounds

/-! Definitions copied from `AnisotropicLocalLaws.Fluctuation.LinearBound` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter

open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section Stoch

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {U : ℕ → Type*} {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {z : ∀ n, U n → ℂ} {PiD : ∀ n, U n → Matrix (Ix p n) (Ix p n) ℂ}
  {im_m φ : ∀ n, U n → ℝ} {K : ℝ} [∀ n, IsProbabilityMeasure (μ n)]

/-- `ϱ_φ² = (Im m + φ)/(n η)`. -/
noncomputable def rho2 (z : ∀ n, U n → ℂ) (im_m φ : ∀ n, U n → ℝ) (n : ℕ) (u : U n) : ℝ :=
  (n : ℝ)⁻¹ * nrho z im_m φ n u

/-- `|∂^l Q_{xy}|` at the current value of the entry. -/
noncomputable def derQ (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (A : ∀ n, Matrix (Fin n) (Fin n) ℝ) (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ)
    (z : ∀ n, U n → ℂ) (l n : ℕ) (u : Standing.Dx U p n × MBall p n) (ω : Ω n) : ℝ :=
  ‖iteratedDeriv l (fun t => u.1.2.1.1.1 ⬝ᵥ (Qmat (B n) (A n) (z n u.1.1) u.2.1
    (replaceRealEntry (Z n ω) u.1.2.2.1 u.1.2.2.2 t) *ᵥ u.1.2.1.2.1)) (Z n ω u.1.2.2.1 u.1.2.2.2)‖

end Stoch

end AnisotropicLocalLaws
