import AnisotropicLocalLaws.LocalLaw.FullSpectrum

/-! # Averaged comparison near edges and outside the support

`comparison_general_edge` controls the averaged error on regular edge domains,
using the square root of the distance to the edge plus the spectral height.
`comparison_general_exterior` gives the corresponding exterior bound with
constant separation function one. Both use the bounded entry assumptions.
-/

open MeasureTheory Filter Finset
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z Zt : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χ χt : ℕ → ℝ} {τ₀ C4 cχ C4t ct τ τA τ' : ℝ} {Atoms : ℕ → Set ℝ} {e : ℕ → ℝ} {N : ℕ}

/-- For a sequence of regular edges, a matrix satisfying the bounded entry
assumptions has averaged error dominated by `compErr` on the edge domain,
with separation `√(|Re z - e| + Im z)`. -/
theorem comparison_general_edge (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (E : SuppEv μ p Zt χt C4t ct)
    (hτ : 0 < τ) (hτ1 : τ < 1) (hτ' : τ' ≤ edgeTau τ₀ τ) (hN : 1 ≤ N)
    (hR : ∀ n, N ≤ n → (ThetaEdgeN τ τA τ' Atoms e n).Nonempty →
      ∃ he, IsRegularEdge (B n) (A n) τ (e n) he) :
    ODom μ (fun n (u : DomLab N (ThetaEdgeN τ τA τ' Atoms e) n) ω =>
        mn (B n) (A n) u.1 (Zt n ω) - mdet (B n) (A n) u.1)
      (fun n u _ => compErr (fun n (u : DomLab N (ThetaEdgeN τ τA τ' Atoms e) n) => u.1)
        (fun n u => (mdet (B n) (A n) u.1).im) (fun n u => gEdge e n u.1)
        (max 1 (2 * √C4t)) n u) := by
  have hs : ∀ n, ∃ he, N ≤ n → (edgeStrip τ τ τA τ' Atoms e n).Nonempty →
      IsRegularEdge (B n) (A n) τ (e n) he := fun n => by
    by_cases h : N ≤ n ∧ (edgeStrip τ τ τA τ' Atoms e n).Nonempty
    · obtain ⟨x, hx⟩ := hR n h.1 (by rw [← edgeStrip_self]; exact h.2)
      exact ⟨x, fun _ _ => hx⟩
    · exact ⟨0, fun a b => absurd ⟨a, b⟩ h⟩
  choose he hhe using hs
  have M := H.strip_modelDet hτ le_rfl hτ1.le hτ' hN hhe
  have key := comparison_general_dom (g := gEdge e) (Cg := √(τ' + τ⁻¹)) M E
    (edgeStrip.eta_ge hτ hN) (fun _ _ => Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (fun _ u => Real.sqrt_le_sqrt (add_le_add u.2.2.2.2 u.2.2.1.2.2.2.1))
    (stripClo_pos hτ H.tau_pos hτ) (H.strip_im hτ le_rfl hτ1.le hτ' hN hhe)
    (H.bddLaw_strip hτ le_rfl hτ1 hτ' hN hhe)
    (greenComparison M (edgeStrip.eta_ge hτ hN) (H.bddLaw_strip hτ le_rfl hτ1 hτ' hN hhe))
  rwa [edgeStrip_self] at key

/-- On the exterior domain, the bounded entry assumptions give averaged error
dominated by `compErr` with separation function one. -/
theorem comparison_general_exterior (H : ModelSeq μ p B A Z χ τ₀ C4 cχ)
    (E : SuppEv μ p Zt χt C4t ct) (hτ : 0 < τ) (hτ1 : τ < 1) (h' : 0 < τ') (h1' : τ' < 1) :
    ODom μ (fun n (u : DomLab 1 (ThetaExt p B A τ τA τ' Atoms) n) ω =>
        mn (B n) (A n) u.1 (Zt n ω) - mdet (B n) (A n) u.1)
      (fun n u _ => compErr (fun n (u : DomLab 1 (ThetaExt p B A τ τA τ' Atoms) n) => u.1)
        (fun n u => (mdet (B n) (A n) u.1).im) (fun _ _ => 1) (max 1 (2 * √C4t)) n u) :=
  comparison_general_ext H E hτ hτ1 h' h1' (greenExt_of_lemma comparisonLemma H hτ hτ1 h' h1')

end AnisotropicLocalLaws
