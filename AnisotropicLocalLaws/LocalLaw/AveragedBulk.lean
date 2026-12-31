import AnisotropicLocalLaws.LocalLaw.Main

/-! # Averaged comparison on regular bulk components

`comparison_general_bulk` bounds the averaged resolvent error by the comparison error scale
on a sequence of regular bulk domains with a common positive interior bound.
It applies to matrices satisfying the bounded entry assumptions and uses
constant separation function one.
-/

open MeasureTheory Filter Finset
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z Zt : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χ χt : ℕ → ℝ} {τ₀ C4 cχ C4t ct τ τA τ' c₀ : ℝ} {Atoms : ℕ → Set ℝ} {l r : ℕ → ℝ} {N : ℕ}

/-- For regular bulk components with a common positive interior bound, a matrix
satisfying the bounded entry assumptions has averaged error dominated by `compErr`
on the bulk domain, with separation function one. -/
theorem comparison_general_bulk (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (E : SuppEv μ p Zt χt C4t ct)
    (hτ : 0 < τ) (hτ1 : τ < 1) (h' : 0 < τ') (h1' : τ' < 1) (hN : 1 ≤ N) (hc : 0 < c₀)
    (hR : ∀ n, N ≤ n → (ThetaBulkN τ τA τ' Atoms l r n).Nonempty →
      ∃ c : ℝ → ℝ, RegBulk (B n) (A n) (l n) (r n) τ c ∧ c₀ ≤ c (τ' / 2)) :
    ODom μ (fun n (u : DomLab N (ThetaBulkN τ τA τ' Atoms l r) n) ω =>
        mn (B n) (A n) u.1 (Zt n ω) - mdet (B n) (A n) u.1)
      (fun n u _ => compErr (fun n (u : DomLab N (ThetaBulkN τ τA τ' Atoms l r) n) => u.1)
        (fun n u => (mdet (B n) (A n) u.1).im) (fun _ _ => 1) (max 1 (2 * √C4t)) n u) := by
  obtain ⟨w0, w1⟩ := bulkOm_mem hc h' h1'
  have V := vertDom_bulk τ τA τ' Atoms l r
  have hh := H.bulk_imh_ge hτ h' h1' hN Atoms l r hR
  exact comparison_general_dom (g := fun _ _ => 1) (Cg := 1) (H.imh_modelDet V hτ hN w0 w1 hh) E
    (V.eta_ge hτ hN) (fun _ _ => zero_le_one) zero_le_one (fun _ _ => le_rfl)
    (cm := imhLow (bulkOm c₀ τ') τ τ₀ * τ) (mul_pos (imhLow_pos w0 hτ H.tau_pos) hτ)
    (fun _ u => H.imh_im V hτ hN w0 w1 hh u.2.1 u.2.2) (H.bddLaw_imh V hτ hτ1 hN w0 w1 hh)
    (greenComparison_bulk H hτ hτ1 h' h1' hN hc hR)

end AnisotropicLocalLaws
