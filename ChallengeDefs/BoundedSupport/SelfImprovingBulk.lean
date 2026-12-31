import Mathlib
import ChallengeDefs.LocalLaw.BulkDomain

/-! Definitions copied from `AnisotropicLocalLaws.BoundedSupport.SelfImprovingBulk` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Finset

open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u v

namespace AnisotropicLocalLaws

section Defs

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- Improved averaged, auxiliary scalar, and anisotropic error bounds on a domain,
with improved profile `PhiT` and stability function `g`. -/
def SelfImpLaw (μ : ∀ n, Measure (Ω n)) (p : ℕ → ℕ) (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (A : ∀ n, Matrix (Fin n) (Fin n) ℝ) (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ)
    (χ : ℕ → ℝ) (g φ : ℕ → ℂ → ℝ) (N : ℕ) (S : ℕ → Set ℂ) : Prop :=
  SDom μ (fun n (u : DomLab N S n) ω => ‖mn (B n) (A n) u.1 (Z n ω) - mdet (B n) (A n) u.1‖)
      (fun n u _ =>
        PhiT (fun n (u : DomLab N S n) => u.1) (fun n u => (mdet (B n) (A n) u.1).im)
            (fun n u => φ n u.1) χ n u ^ 2 /
          (g n u.1 + PhiT (fun n (u : DomLab N S n) => u.1)
            (fun n u => (mdet (B n) (A n) u.1).im) (fun n u => φ n u.1) χ n u)) ∧
    SDom μ (fun n (u : DomLab N S n) ω =>
        ‖qn (B n) (A n) u.1 (Z n ω) - phi (A n) (mdet (B n) (A n) u.1)‖)
      (fun n u _ => PhiT (fun n (u : DomLab N S n) => u.1)
        (fun n u => (mdet (B n) (A n) u.1).im) (fun n u => φ n u.1) χ n u) ∧
    ODomMat μ (fun n (u : DomLab N S n) ω => Jmat (B n) (A n) u.1 (Z n ω) -
        Pimat (B n) (A n) u.1 (mdet (B n) (A n) u.1))
      (fun n u _ => PhiT (fun n (u : DomLab N S n) => u.1)
        (fun n u => (mdet (B n) (A n) u.1).im) (fun n u => φ n u.1) χ n u)

end Defs

end AnisotropicLocalLaws
