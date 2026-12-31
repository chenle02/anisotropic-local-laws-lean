import Mathlib
import ChallengeDefs.LocalLaw.EdgeDomain

/-! Definitions copied from `AnisotropicLocalLaws.LocalLaw.BulkDomain` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Metric Set

open scoped Matrix Matrix.Norms.L2Operator BigOperators Topology

universe u v

namespace AnisotropicLocalLaws

variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χ : ℕ → ℝ} {τ₀ C4 cχ τ τA τ' ω : ℝ} {N : ℕ} {S : ℕ → Set ℂ}

/-- The constant `K` where `Im h ≥ ω`. -/
noncomputable def imhK (ω τ τ₀ : ℝ) : ℝ := |imhUp ω τ τ₀| + 2 * τ⁻¹ + τ₀⁻¹

/-- The value of `ω` on `Θ^bulk`: `½ min{c₀, τ'}`. -/
noncomputable def bulkOm (c₀ τ' : ℝ) : ℝ := 1 / 2 * min c₀ τ'

end AnisotropicLocalLaws
