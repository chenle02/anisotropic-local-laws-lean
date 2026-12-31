import Mathlib
import ChallengeDefs.Dyson.ExistsUnique
import ChallengeDefs.Resolvent.DerivativeBounds

/-! Definitions copied from `AnisotropicLocalLaws.Resolvent.ModelBounds` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter

open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section Det

variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]

variable {B : Matrix p p ℝ} {A : Matrix n n ℝ} {z m : ℂ}

/-- Deterministic bounds on `B`, `A`, `z` and the resolvent matrices at a scalar solution `m`, with
constant `K`. -/
structure DetBounds (B : Matrix p p ℝ) (A : Matrix n n ℝ) (z m : ℂ) (K : ℝ) : Prop where
  one_le : 1 ≤ K
  symm_B : Bᵀ = B
  symm_A : Aᵀ = A
  im_z : 0 < z.im
  solves : SolvesDyson B A z m
  aspect : (Fintype.card p : ℝ) ≤ K * Fintype.card n
  aspect_low : (Fintype.card n : ℝ) ≤ K * Fintype.card p
  norm_A : ‖cx A‖ ≤ K
  norm_B : ‖cx B‖ ≤ K
  norm_z : ‖z‖ ≤ K
  norm_M : ‖Mof B z (phi A m)‖ ≤ K
  norm_R : ‖Rof A m‖ ≤ K

variable {K : ℝ}

end Det

/-- Symmetry, norm and aspect ratio bounds, a bounded upper half-plane domain,
a high-probability noise norm bound, and an initial anisotropic resolvent error bound. -/
structure Model {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    {U : ℕ → Type*} (p : ℕ → ℕ) (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (A : ∀ n, Matrix (Fin n) (Fin n) ℝ) (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ)
    (z : ∀ n, U n → ℂ) (φ : ∀ n, U n → ℝ) (K : ℝ) : Prop where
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
  phi_nonneg : ∀ n u, 0 ≤ φ n u
  norm_M : ∀ n u, ‖Mof (B n) (z n u) (phi (A n) (mdet (B n) (A n) (z n u)))‖ ≤ K
  norm_R : ∀ n u, ‖Rof (A n) (mdet (B n) (A n) (z n u))‖ ≤ K
  norm_Z : WHP μ fun n => {ω | ‖(Z n ω).map Complex.ofReal‖ ≤ K}
  close : ODomMat μ (fun n u ω => Jmat (B n) (A n) (z n u) (Z n ω) -
    Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u))) (fun n u _ => φ n u)

end AnisotropicLocalLaws
