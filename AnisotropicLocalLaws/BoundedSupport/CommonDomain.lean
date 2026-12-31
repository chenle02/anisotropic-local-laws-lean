import AnisotropicLocalLaws.BoundedSupport.BulkAndExterior
import AnisotropicLocalLaws.Eigenvalues.AtomsAndGaps
import AnisotropicLocalLaws.LocalLaw.FullSpectrumFromInputs

/-! # Local laws on regular edge strips

`truncated_strip` proves anisotropic and averaged local laws on a sequence of edge strips.
The centers must be regular support edges whenever the strip is nonempty.
-/


open MeasureTheory Filter Metric Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators Topology

universe u v

namespace AnisotropicLocalLaws

variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χ : ℕ → ℝ} {τ₀ C4 cχ τ τA τ' : ℝ} {Atoms : ℕ → Set ℝ} {N : ℕ}
  {Ω' : ℕ → Type v} [∀ n, MeasurableSpace (Ω' n)] {μ' : ∀ n, Measure (Ω' n)}
  [∀ n, IsProbabilityMeasure (μ' n)] {Z' : ∀ n, Ω' n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χ' : ℕ → ℝ} {C4' c' : ℝ}

/-- On nonempty strips centered at regular support edges, bounded support arrays satisfy
the anisotropic bound `χ + PsiT` and the averaged bound `PsiAv`. -/
theorem truncated_strip (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hτ : 0 < τ) (hτ1 : τ < 1)
    (hτ' : τ' ≤ edgeTau τ₀ τ) (hN : 1 ≤ N) {e he : ℕ → ℝ}
    (hR : ∀ n, N ≤ n → (edgeStrip τ τ τA τ' Atoms e n).Nonempty →
      IsRegularEdge (B n) (A n) τ (e n) (he n))
    (hE : ∀ n, N ≤ n → (edgeStrip τ τ τA τ' Atoms e n).Nonempty → e n ∈ detEdges (B n) (A n))
    (E : Entries μ' p Z' χ' C4' c') (hχ' : ∀ᶠ n : ℕ in atTop, χ' n ≤ (n : ℝ) ^ (-c')) :
    ODomMat μ' (fun n (u : DomLab N (edgeStrip τ τ τA τ' Atoms e) n) ω =>
        Jmat (B n) (A n) u.1 (Z' n ω) - Pimat (B n) (A n) u.1 (mdet (B n) (A n) u.1))
      (fun n u _ => χ' n + PsiT (fun n (u : DomLab N (edgeStrip τ τ τA τ' Atoms e) n) => u.1)
        (fun n u => (mdet (B n) (A n) u.1).im) n u) ∧
    SDom μ' (fun n (u : DomLab N (edgeStrip τ τ τA τ' Atoms e) n) ω =>
        ‖mn (B n) (A n) u.1 (Z' n ω) - mdet (B n) (A n) u.1‖)
      (fun n u _ => PsiAv (fun n (u : DomLab N (edgeStrip τ τ τA τ' Atoms e) n) => u.1)
        (fun n u => infDist u.1.re (detEdges (B n) (A n))) χ' n u) := by
  obtain ⟨-, h2, h3⟩ := H.bddLaw_strip hτ le_rfl hτ1 hτ' hN hR Ω' μ' Z' χ' C4' c' E hχ'
  refine ⟨h3, ?_⟩
  refine cor_av (fun n (u : DomLab N (edgeStrip τ τ τA τ' Atoms e) n) => u.1)
    (fun n u => infDist u.1.re (detEdges (B n) (A n))) (fun n u => gEdge e n u.1) χ' (C := 0)
    E.χ_nonneg (fun n u => u.2.2.1.1) (fun n u => Or.inl (Real.sqrt_le_sqrt ?_)) h2
  have h1 : infDist u.1.re (detEdges (B n) (A n)) ≤ |u.1.re - e n| := by
    rw [← Real.dist_eq]
    exact infDist_le_dist_of_mem (hE n u.2.1 ⟨u.1, u.2.2⟩)
  linarith

end AnisotropicLocalLaws
