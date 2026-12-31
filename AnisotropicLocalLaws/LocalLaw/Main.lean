import AnisotropicLocalLaws.Comparison.GreenFunction
import AnisotropicLocalLaws.LocalLaw.AveragedAllEdges
import AnisotropicLocalLaws.LocalLaw.BulkUniformInComponent

/-! # Averaged edge laws and exterior local laws

`strip_average` gives averaged scale 1/(nη) on strips near regular edges.
`exterior_local_laws` gives anisotropic scale χ + Ψ and averaged scale 1/(nη)
on the exterior domain. `greenComparison_bulk` supplies Green function comparison
on regular bulk domains with a common positive interior bound.
-/

open MeasureTheory Filter Finset
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

section Fixed
variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χ : ℕ → ℝ} {τ₀ C4 cχ ε τ τA τ' c₀ : ℝ} {Atoms : ℕ → Set ℝ} {e he l r : ℕ → ℝ} {N : ℕ}

/-- Under the standing assumptions and edge regularity, the averaged error is
dominated by `1/(nη)` on the edge strip with lower cutoff n⁻¹⁺ᵋ, where `0 < ε ≤ τ`. -/
theorem strip_average (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hε0 : 0 < ε) (hετ : ε ≤ τ)
    (hτ1 : τ < 1) (hτ' : τ' ≤ edgeTau τ₀ τ) (hN : 1 ≤ N)
    (hR : ∀ n, N ≤ n → (edgeStrip ε τ τA τ' Atoms e n).Nonempty →
      IsRegularEdge (B n) (A n) τ (e n) (he n)) :
    SDom μ (fun n (u : DomLab N (edgeStrip ε τ τA τ' Atoms e) n) ω =>
        ‖mn (B n) (A n) u.1 (Z n ω) - mdet (B n) (A n) u.1‖)
      (fun n u _ => ((n : ℝ) * u.1.im)⁻¹) :=
  main_strip_average H hε0 hετ hτ1 hτ' hN hR
    (greenComparison (H.strip_modelDet hε0 hετ hτ1.le hτ' hN hR) (edgeStrip.eta_ge hε0 hN)
      (H.bddLaw_strip hε0 hετ hτ1 hτ' hN hR))

/-- The standing assumptions give anisotropic scale χ + Ψ and averaged scale `1/(nη)`
on the exterior domain, with any specified atom exclusion set. -/
theorem exterior_local_laws (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hτ : 0 < τ) (hτ1 : τ < 1)
    (h' : 0 < τ') (h1' : τ' < 1) :
    ODomMat μ (fun n (u : DomLab 1 (ThetaExt p B A τ τA τ' Atoms) n) ω =>
        Jmat (B n) (A n) u.1 (Z n ω) - Pimat (B n) (A n) u.1 (mdet (B n) (A n) u.1))
      (fun n u _ => χ n + PsiT (fun n (u : DomLab 1 (ThetaExt p B A τ τA τ' Atoms) n) => u.1)
        (fun n u => (mdet (B n) (A n) u.1).im) n u) ∧
    SDom μ (fun n (u : DomLab 1 (ThetaExt p B A τ τA τ' Atoms) n) ω =>
        ‖mn (B n) (A n) u.1 (Z n ω) - mdet (B n) (A n) u.1‖)
      (fun n u _ => ((n : ℝ) * u.1.im)⁻¹) :=
  local_law_exterior_subdomain H hτ hτ1 h' h1'
    (greenComparison (H.ext_modelDet hτ hτ1 h' h1') (ThetaExt.eta_ge hτ)
      (H.bddLaw_ext hτ hτ1 h' h1'))

omit [∀ n, IsProbabilityMeasure (μ n)] in
/-- Green function comparison holds on regular bulk domains with a common interior bound. -/
theorem greenComparison_bulk (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hτ : 0 < τ) (hτ1 : τ < 1)
    (h' : 0 < τ') (h1' : τ' < 1) (hN : 1 ≤ N) (hc : 0 < c₀)
    (hR : ∀ n, N ≤ n → (ThetaBulkN τ τA τ' Atoms l r n).Nonempty →
      ∃ c : ℝ → ℝ, RegBulk (B n) (A n) (l n) (r n) τ c ∧ c₀ ≤ c (τ' / 2)) :
    GreenComparison.{u} p B A N (ThetaBulkN τ τA τ' Atoms l r) := by
  obtain ⟨w0, w1⟩ := bulkOm_mem hc h' h1'
  have V := vertDom_bulk τ τA τ' Atoms l r
  have hh := H.bulk_imh_ge hτ h' h1' hN Atoms l r hR
  exact greenComparison (H.imh_modelDet V hτ hN w0 w1 hh) (V.eta_ge hτ hN)
    (H.bddLaw_imh V hτ hτ1 hN w0 w1 hh)

end Fixed

end AnisotropicLocalLaws
