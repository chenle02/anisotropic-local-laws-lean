import Mathlib
import ChallengeDefs.BoundedSupport.Subdomains
import ChallengeDefs.Truncation.Matrix

/-! Definitions copied from `AnisotropicLocalLaws.Truncation.Transfer` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Finset ProbabilityTheory

open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

variable {U : ℕ → Type*} {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {z : ∀ n, U n → ℂ} {K : ℝ}

/-- Symmetry, bounded matrix norms and aspect ratio, an upper half-plane domain,
and bounds for the deterministic resolvents. -/
structure ModelDet (p : ℕ → ℕ) (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (A : ∀ n, Matrix (Fin n) (Fin n) ℝ) (z : ∀ n, U n → ℂ) (K : ℝ) : Prop where
  one_le : 1 ≤ K
  pos : ∀ n, U n → 1 ≤ n
  symm_B : ∀ n, (B n)ᵀ = B n
  symm_A : ∀ n, (A n)ᵀ = A n
  aspect : ∀ n, (p n : ℝ) ≤ K * n
  aspect_low : ∀ n : ℕ, (n : ℝ) ≤ K * (p n : ℝ)
  norm_A : ∀ n, ‖cx (A n)‖ ≤ K
  norm_B : ∀ n, ‖cx (B n)‖ ≤ K
  im_z : ∀ n u, 0 < (z n u).im
  norm_z : ∀ n u, ‖z n u‖ ≤ K
  norm_M : ∀ n u, ‖Mof (B n) (z n u) (phi (A n) (mdet (B n) (A n) (z n u)))‖ ≤ K
  norm_R : ∀ n u, ‖Rof (A n) (mdet (B n) (A n) (z n u))‖ ≤ K

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χ : ℕ → ℝ} {C4 cχ ε : ℝ}

end AnisotropicLocalLaws
