import AnisotropicLocalLaws.LocalLaw.BulkDomain

/-! # Local laws on edge strips and regular bulk components

`main_strip_law` gives anisotropic and averaged bounds on a strip near a regular edge.
`main_bulk_law` gives the corresponding bounds for regular bulk components.
`main_strip_average` and `main_bulk_average` improve the averaged scale to 1/(nη)
under Green function comparison on their respective domains.
-/

open MeasureTheory Filter Finset ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

section Edge
variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χ : ℕ → ℝ} {τ₀ C4 cχ ε τ τA τ' : ℝ} {Atoms : ℕ → Set ℝ} {e he : ℕ → ℝ} {N : ℕ}

/-- The standing assumptions and regularity of the edges give the anisotropic and
averaged local laws on the edge strip with lower cutoff n⁻¹⁺ᵋ. -/
theorem main_strip_law (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hε0 : 0 < ε) (hετ : ε ≤ τ)
    (hτ1 : τ < 1) (hτ' : τ' ≤ edgeTau τ₀ τ) (hN : 1 ≤ N)
    (hR : ∀ n, N ≤ n → (edgeStrip ε τ τA τ' Atoms e n).Nonempty →
      IsRegularEdge (B n) (A n) τ (e n) (he n)) :
    OrigLaw μ p B A Z χ (gEdge e) N (edgeStrip ε τ τA τ' Atoms e) :=
  law_transfer (H.strip_modelDet hε0 hετ hτ1.le hτ' hN hR) H.c1 H.c4 H.C4_pos.le
    (edgeStrip.eta_ge hε0 hN) (fun _ _ => Real.sqrt_nonneg _) (H.bddLaw_strip hε0 hετ hτ1 hτ' hN hR)

/-- **`|m_n - m| ≺ 1/(nη)` on the strip for `Z`**, from `GreenComparison`. -/
theorem main_strip_average (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hε0 : 0 < ε) (hετ : ε ≤ τ)
    (hτ1 : τ < 1) (hτ' : τ' ≤ edgeTau τ₀ τ) (hN : 1 ≤ N)
    (hR : ∀ n, N ≤ n → (edgeStrip ε τ τA τ' Atoms e n).Nonempty →
      IsRegularEdge (B n) (A n) τ (e n) (he n))
    (G : GreenComparison.{u} p B A N (edgeStrip ε τ τA τ' Atoms e)) :
    SDom μ (fun n (u : DomLab N (edgeStrip ε τ τA τ' Atoms e) n) ω =>
        ‖mn (B n) (A n) u.1 (Z n ω) - mdet (B n) (A n) u.1‖)
      (fun n u _ => ((n : ℝ) * u.1.im)⁻¹) :=
  chi_free_transfer (g := gEdge e) (H.strip_modelDet hε0 hετ hτ1.le hτ' hN hR) H.c1 H.c4
    H.C4_pos.le hε0 (edgeStrip.eta_ge hε0 hN) (fun _ u => u.2.2.1.2.2.2.1)
    (fun _ u => gEdge_ge hε0 (hετ.trans hτ1.le) u.2.2.1.1 u.2.2.1.2.2.2.1)
    (stripClo_pos hε0 H.tau_pos (hε0.trans_le hετ)) (H.strip_im hε0 hετ hτ1.le hτ' hN hR)
    (H.bddLaw_strip hε0 hετ hτ1 hτ' hN hR) G

end Edge

section Bulk
variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χ : ℕ → ℝ} {τ₀ C4 cχ τ τA τ' c₀ : ℝ} {Atoms : ℕ → Set ℝ} {l r : ℕ → ℝ} {N : ℕ}

/-- The standing assumptions and regular bulk components with a common positive
interior bound give the anisotropic and averaged local laws with separation function one. -/
theorem main_bulk_law (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hτ : 0 < τ) (hτ1 : τ < 1) (h' : 0 < τ')
    (h1' : τ' < 1) (hN : 1 ≤ N) (hc : 0 < c₀)
    (hR : ∀ n, N ≤ n → (ThetaBulkN τ τA τ' Atoms l r n).Nonempty →
      ∃ c : ℝ → ℝ, RegBulk (B n) (A n) (l n) (r n) τ c ∧ c₀ ≤ c (τ' / 2)) :
    OrigLaw μ p B A Z χ (fun _ _ => 1) N (ThetaBulkN τ τA τ' Atoms l r) := by
  obtain ⟨w0, w1⟩ := bulkOm_mem hc h' h1'
  have V := vertDom_bulk τ τA τ' Atoms l r
  have hh := H.bulk_imh_ge hτ h' h1' hN Atoms l r hR
  exact law_transfer (H.imh_modelDet V hτ hN w0 w1 hh) H.c1 H.c4 H.C4_pos.le (V.eta_ge hτ hN)
    (fun _ _ => zero_le_one) (H.bddLaw_imh V hτ hτ1 hN w0 w1 hh)

/-- The standing assumptions, bulk regularity, and Green function comparison give
averaged error dominated by `1/(nη)` on the bulk domain. -/
theorem main_bulk_average (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hτ : 0 < τ) (hτ1 : τ < 1)
    (h' : 0 < τ') (h1' : τ' < 1) (hN : 1 ≤ N) (hc : 0 < c₀)
    (hR : ∀ n, N ≤ n → (ThetaBulkN τ τA τ' Atoms l r n).Nonempty →
      ∃ c : ℝ → ℝ, RegBulk (B n) (A n) (l n) (r n) τ c ∧ c₀ ≤ c (τ' / 2))
    (G : GreenComparison.{u} p B A N (ThetaBulkN τ τA τ' Atoms l r)) :
    SDom μ (fun n (u : DomLab N (ThetaBulkN τ τA τ' Atoms l r) n) ω =>
        ‖mn (B n) (A n) u.1 (Z n ω) - mdet (B n) (A n) u.1‖)
      (fun n u _ => ((n : ℝ) * u.1.im)⁻¹) := by
  obtain ⟨w0, w1⟩ := bulkOm_mem hc h' h1'
  have V := vertDom_bulk τ τA τ' Atoms l r
  have hh := H.bulk_imh_ge hτ h' h1' hN Atoms l r hR
  exact chi_free_transfer (g := fun _ _ => 1) (H.imh_modelDet V hτ hN w0 w1 hh) H.c1 H.c4
    H.C4_pos.le hτ (V.eta_ge hτ hN) (fun n u => V.high n _ u.2.2)
    (fun n u => tau_eta_le_one hτ (V.high n _ u.2.2)) (mul_pos (imhLow_pos w0 hτ H.tau_pos) hτ)
    (fun n u => H.imh_im V hτ hN w0 w1 hh u.2.1 u.2.2) (H.bddLaw_imh V hτ hτ1 hN w0 w1 hh) G

end Bulk

end AnisotropicLocalLaws
