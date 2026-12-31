import AnisotropicLocalLaws.Comparison.AlmostSure
import AnisotropicLocalLaws.LocalLaw.AveragedBulk
import AnisotropicLocalLaws.LocalLaw.AveragedEdgeAndExterior

/-! # Averaged comparison on edge, bulk, and exterior domains

`comparison_general_edge_test` gives a uniform averaged bound near regular edges.
`comparison_general_bulk_test` treats regular bulk intervals.
`comparison_general_exterior_test` treats the exterior, with almost sure entry support bounds.
-/

open MeasureTheory Filter Finset
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u v

namespace AnisotropicLocalLaws

section General
variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z Zt : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χ χt : ℕ → ℝ} {τ₀ C4 cχ C4t ct τ τA τ' c₀ : ℝ} {Atoms : ℕ → Set ℝ}
  {e l r : ℕ → ℝ} {N : ℕ}

/-- An averaged comparison bound on a regular edge domain for an ensemble with almost
sure entry bounds and the stated entry moments. -/
theorem comparison_general_edge_test (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (E : SuppEvAS μ p Zt χt C4t ct)
    (hτ : 0 < τ) (hτ1 : τ < 1) (hτ' : τ' ≤ edgeTau τ₀ τ) (hN : 1 ≤ N)
    (hR : ∀ n, N ≤ n → (ThetaEdgeN τ τA τ' Atoms e n).Nonempty →
      ∃ he, IsRegularEdge (B n) (A n) τ (e n) he) :
    ODom μ (fun n (u : DomLab N (ThetaEdgeN τ τA τ' Atoms e) n) ω =>
        mn (B n) (A n) u.1 (Zt n ω) - mdet (B n) (A n) u.1)
      (fun n u _ => compErr (fun n (u : DomLab N (ThetaEdgeN τ τA τ' Atoms e) n) => u.1)
        (fun n u => (mdet (B n) (A n) u.1).im) (fun n u => gEdge e n u.1)
        (max 1 (2 * √C4t)) n u) := by
  have h := comparison_general_edge H E.suppEv hτ hτ1 hτ' hN hR
  refine h.congr_ae_left (Eventually.of_forall fun n w => ?_)
  filter_upwards [asZ_ae_eq μ χt Zt n] with ω hω
  simp only [hω]

/-- An averaged comparison bound on a regular bulk domain with a uniform regularity
lower bound and almost sure entry bounds. -/
theorem comparison_general_bulk_test (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (E : SuppEvAS μ p Zt χt C4t ct)
    (hτ : 0 < τ) (hτ1 : τ < 1) (h' : 0 < τ') (h1' : τ' < 1) (hN : 1 ≤ N) (hc : 0 < c₀)
    (hR : ∀ n, N ≤ n → (ThetaBulkN τ τA τ' Atoms l r n).Nonempty →
      ∃ c : ℝ → ℝ, RegBulk (B n) (A n) (l n) (r n) τ c ∧ c₀ ≤ c (τ' / 2)) :
    ODom μ (fun n (u : DomLab N (ThetaBulkN τ τA τ' Atoms l r) n) ω =>
        mn (B n) (A n) u.1 (Zt n ω) - mdet (B n) (A n) u.1)
      (fun n u _ => compErr (fun n (u : DomLab N (ThetaBulkN τ τA τ' Atoms l r) n) => u.1)
        (fun n u => (mdet (B n) (A n) u.1).im) (fun _ _ => 1) (max 1 (2 * √C4t)) n u) := by
  have h := comparison_general_bulk H E.suppEv hτ hτ1 h' h1' hN hc hR
  refine h.congr_ae_left (Eventually.of_forall fun n w => ?_)
  filter_upwards [asZ_ae_eq μ χt Zt n] with ω hω
  simp only [hω]

/-- An averaged comparison bound on the exterior domain for an ensemble with almost
sure entry bounds. -/
theorem comparison_general_exterior_test (H : ModelSeq μ p B A Z χ τ₀ C4 cχ)
    (E : SuppEvAS μ p Zt χt C4t ct) (hτ : 0 < τ) (hτ1 : τ < 1) (h' : 0 < τ') (h1' : τ' < 1) :
    ODom μ (fun n (u : DomLab 1 (ThetaExt p B A τ τA τ' Atoms) n) ω =>
        mn (B n) (A n) u.1 (Zt n ω) - mdet (B n) (A n) u.1)
      (fun n u _ => compErr (fun n (u : DomLab 1 (ThetaExt p B A τ τA τ' Atoms) n) => u.1)
        (fun n u => (mdet (B n) (A n) u.1).im) (fun _ _ => 1) (max 1 (2 * √C4t)) n u) := by
  have h := comparison_general_exterior (τA := τA) (Atoms := Atoms) H E.suppEv hτ hτ1 h' h1'
  refine h.congr_ae_left (Eventually.of_forall fun n w => ?_)
  filter_upwards [asZ_ae_eq μ χt Zt n] with ω hω
  simp only [hω]

end General

end AnisotropicLocalLaws
