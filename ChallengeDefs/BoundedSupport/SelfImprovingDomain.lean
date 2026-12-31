import Mathlib
import ChallengeDefs.BoundedSupport.SelfImprovingBulk

/-! Definitions copied from `AnisotropicLocalLaws.BoundedSupport.SelfImprovingDomain` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Finset

open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u v

namespace AnisotropicLocalLaws

inductive SubDom (p : ℕ → ℕ) (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (A : ∀ n, Matrix (Fin n) (Fin n) ℝ) (τ₀ : ℝ) :
    ℝ → ℕ → (ℕ → Set ℂ) → (ℕ → ℂ → ℝ) → Prop
  | ext {τ τA τ' : ℝ} {Atoms : ℕ → Set ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) (h' : 0 < τ')
      (h1' : τ' < 1) : SubDom p B A τ₀ τ 1 (ThetaExt p B A τ τA τ' Atoms) (fun _ _ => 1)
  | bulk {τ τA τ' c₀ : ℝ} {Atoms : ℕ → Set ℝ} {l r : ℕ → ℝ} {N : ℕ} (hτ : 0 < τ) (hτ1 : τ < 1)
      (h' : 0 < τ') (h1' : τ' < 1) (hN : 1 ≤ N) (hc : 0 < c₀)
      (hR : ∀ n, N ≤ n → (ThetaBulkN τ τA τ' Atoms l r n).Nonempty →
        ∃ c : ℝ → ℝ, RegBulk (B n) (A n) (l n) (r n) τ c ∧ c₀ ≤ c (τ' / 2)) :
      SubDom p B A τ₀ τ N (ThetaBulkN τ τA τ' Atoms l r) (fun _ _ => 1)
  | edge {τ τA τ' : ℝ} {Atoms : ℕ → Set ℝ} {e he : ℕ → ℝ} {N : ℕ} (hτ : 0 < τ) (hτ1 : τ < 1)
      (hτ' : τ' ≤ edgeTau τ₀ τ) (hN : 1 ≤ N)
      (hR : ∀ n, N ≤ n → IsRegularEdge (B n) (A n) τ (e n) (he n)) :
      SubDom p B A τ₀ τ N (ThetaEdgeN τ τA τ' Atoms e) (gEdge e)

end AnisotropicLocalLaws
