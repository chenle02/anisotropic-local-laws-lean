import Mathlib
import ChallengeDefs.Component.ExteriorBounds
import ChallengeDefs.Dyson.LimitingMeasure
import ChallengeDefs.Stability.Segments
import ChallengeDefs.Truncation.Transfer

/-! Definitions copied from `AnisotropicLocalLaws.LocalLaw.ExteriorAnisotropic` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Finset ProbabilityTheory

open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u v

namespace AnisotropicLocalLaws

/-- The standing assumptions for a matrix sequence: symmetry, independent centered
entries with variance 1/n and a fourth moment bound, bounded norms and aspect ratio,
and entry tail control. The positive lower norm bound on A is required at positive sizes. -/
structure ModelSeq {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    (p : ℕ → ℕ) (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ) (A : ∀ n, Matrix (Fin n) (Fin n) ℝ)
    (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ) (χ : ℕ → ℝ) (τ₀ C4 cχ : ℝ) : Prop where
  tau_pos : 0 < τ₀
  tau_lt : τ₀ < 1
  C4_pos : 0 < C4
  symm_B : ∀ n, (B n)ᵀ = B n
  symm_A : ∀ n, (A n)ᵀ = A n
  c1 : ∀ n, IidEntries (μ n) n (p n) (Z n) C4
  norm_A_low : ∀ n, 1 ≤ n → τ₀ ≤ ‖cx (A n)‖
  norm_A : ∀ n, ‖cx (A n)‖ ≤ τ₀⁻¹
  norm_B : ∀ n, ‖cx (B n)‖ ≤ τ₀⁻¹
  aspect_low : ∀ n : ℕ, τ₀ * n ≤ p n
  aspect : ∀ n : ℕ, (p n : ℝ) ≤ τ₀⁻¹ * n
  c4 : EntryTailControl μ p Z χ cχ

/-- The exterior domain for the deterministic law, with a specified excluded atom set. -/
def ThetaExt (p : ℕ → ℕ) (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (A : ∀ n, Matrix (Fin n) (Fin n) ℝ) (τ τA τ' : ℝ) (Atoms : ℕ → Set ℝ) : ℕ → Set ℂ :=
  ThetaOutN τ τA τ' Atoms (fun n => (detLaw (B n) (A n)).support)

end AnisotropicLocalLaws
