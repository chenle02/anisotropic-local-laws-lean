import Mathlib
import ChallengeDefs.Comparison.MatchedLaw
import ChallengeDefs.Fluctuation.AlmostSureEntries
import ChallengeDefs.LocalLaw.ExteriorAnisotropic

/-! Definitions copied from `AnisotropicLocalLaws.BoundedSupport.DeterministicSequences` by `scripts/comparator/generate.py`. -/

open MeasureTheory ProbabilityTheory Filter Set

open scoped Matrix Matrix.Norms.L2Operator BigOperators Topology

universe u

namespace AnisotropicLocalLaws

/-- Symmetry, bounded aspect ratio and matrix norms, and a positive lower norm bound
for `A` at every positive size, with a fixed parameter in `(0, 1)`. -/
structure DeterministicSeq (p : ℕ → ℕ) (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (A : ∀ n, Matrix (Fin n) (Fin n) ℝ) (τ₀ : ℝ) : Prop where
  tau_pos : 0 < τ₀
  tau_lt : τ₀ < 1
  symm_B : ∀ n, 1 ≤ n → (B n)ᵀ = B n
  symm_A : ∀ n, 1 ≤ n → (A n)ᵀ = A n
  norm_A_low : ∀ n, 1 ≤ n → τ₀ ≤ ‖cx (A n)‖
  norm_A : ∀ n, 1 ≤ n → ‖cx (A n)‖ ≤ τ₀⁻¹
  norm_B : ∀ n, 1 ≤ n → ‖cx (B n)‖ ≤ τ₀⁻¹
  aspect_low : ∀ n : ℕ, 1 ≤ n → τ₀ * n ≤ p n
  aspect : ∀ n : ℕ, 1 ≤ n → (p n : ℝ) ≤ τ₀⁻¹ * n

end AnisotropicLocalLaws
