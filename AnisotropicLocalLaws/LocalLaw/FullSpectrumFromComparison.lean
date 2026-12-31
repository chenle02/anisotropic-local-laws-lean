import AnisotropicLocalLaws.Eigenvalues.AtomsAndGaps
import AnisotropicLocalLaws.LocalLaw.FullSpectrumFromInputs

/-! # Green function comparison on spectral subdomains

`ComparisonLemma` states comparison on domains with deterministic and bounded-entry bounds.
`greenExt_of_lemma` applies it to exterior domains, with analogous results for
regular edges, bulk components, and compressed models.
`full_spectrum_of_lemma` obtains the averaged full-domain law from this comparison property.
-/

open MeasureTheory Filter Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u v

namespace AnisotropicLocalLaws

/-- Green function comparison holds on any domain with deterministic model bounds,
height at least 1/n, and a bounded-entry local law. -/
def ComparisonLemma : Prop :=
  ∀ (p : ℕ → ℕ) (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ) (A : ∀ n, Matrix (Fin n) (Fin n) ℝ)
    (K : ℝ) (g : ℕ → ℂ → ℝ) (N : ℕ) (S : ℕ → Set ℂ),
    ModelDet p B A (fun n (u : DomLab N S n) => u.1) K →
    (∀ (n : ℕ) (u : DomLab N S n), (n : ℝ)⁻¹ ≤ u.1.im) →
    BddLaw.{u} p B A g N S → GreenComparison.{u} p B A N S

section Inst
variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χ : ℕ → ℝ} {τ₀ C4 cχ ε τ τA τ' c₀ : ℝ} {Atoms : ℕ → Set ℝ}

/-- `GreenComparison` on the exterior domain, from `ComparisonLemma`. -/
theorem greenExt_of_lemma (L : ComparisonLemma.{u}) (H : ModelSeq μ p B A Z χ τ₀ C4 cχ)
    (hε : 0 < ε) (hε1 : ε < 1) (h' : 0 < τ') (h1' : τ' < 1) : GreenExt.{u} p B A Atoms τ' τA ε :=
  L _ _ _ _ _ _ _ (H.ext_modelDet hε hε1 h' h1') (ThetaExt.eta_ge hε)
    (H.bddLaw_ext hε hε1 h' h1')

/-- `GreenComparison` on the exterior domains of a class, from `ComparisonLemma`. -/
theorem greenAux_of_lemma {t : ℝ} (L : ComparisonLemma.{u}) (hε : 0 < ε) (hε1 : ε < 1) (h' : 0 < τ')
    (h1' : τ' < 1) : GreenAux.{u} t τ' ε :=
  fun _ _ _ _ _ _ _ _ _ _ _ H => greenExt_of_lemma L H hε hε1 h' h1'

/-- The comparison property gives comparison for the auxiliary compressed models. -/
theorem greenCompressed_of_lemma {τs : ℝ} (L : ComparisonLemma.{u}) (h0 : 0 < τ₀) (h01 : τ₀ ≤ 1)
    (hs : 0 < τs) (hs1 : τs ≤ 1) : GreenCompressed.{u} τ₀ τs := by
  obtain ⟨t0, t1⟩ := covTau_mem h0 h01
  obtain ⟨m0, m1⟩ := rigLam_mem h0 h01 hs hs1
  exact greenAux_of_lemma L (by linarith) (by linarith) m0 m1

/-- `GreenComparison` near every sequence of regular edges, from `ComparisonLemma`. -/
theorem greenEdges_of_lemma (L : ComparisonLemma.{u}) (H : ModelSeq μ p B A Z χ τ₀ C4 cχ)
    (hε : 0 < ε) (hετ : ε ≤ τ) (hτ1 : τ < 1) (hτ' : τ' ≤ edgeTau τ₀ τ) :
    GreenEdges.{u} p B A Atoms τ τ' τA ε := by
  intro e he
  have h1 : ∀ n, ∃ x, 1 ≤ n → (edgeStrip ε τ τA τ' Atoms e n).Nonempty →
      IsRegularEdge (B n) (A n) τ (e n) x := fun n => by
    by_cases h : 1 ≤ n ∧ (edgeStrip ε τ τA τ' Atoms e n).Nonempty
    · obtain ⟨x, hx⟩ := he n h.1 h.2
      exact ⟨x, fun _ _ => hx⟩
    · exact ⟨0, fun a b => absurd ⟨a, b⟩ h⟩
  choose x hx using h1
  exact L _ _ _ _ _ _ _ (H.strip_modelDet hε hετ hτ1.le hτ' le_rfl hx) (edgeStrip.eta_ge hε le_rfl)
    (H.bddLaw_strip hε hετ hτ1 hτ' le_rfl hx)

/-- `GreenComparison` on the subdomains that cover `Θ^all`, from `ComparisonLemma`. -/
theorem greenCover_of_lemma (L : ComparisonLemma.{u}) (H : ModelSeq μ p B A Z χ τ₀ C4 cχ)
    (hτ : 0 < τ) (hτ1 : τ < 1) (h' : 0 < τ') (hτ' : τ' ≤ edgeTau τ₀ τ) (hc : 0 < c₀) :
    GreenCover.{u} p B A Atoms τ τ' τA c₀ := by
  have h1' : τ' < 1 := (hτ'.trans (edgeTau_le H.tau_pos hτ hτ1.le)).trans_lt hτ1
  refine ⟨greenExt_of_lemma L H hτ hτ1 h' h1', greenEdges_of_lemma L H hτ le_rfl hτ1 hτ',
    fun s hs => ?_⟩
  obtain ⟨w0, w1⟩ := bulkOm_mem hc h' h1'
  have V := vertDom_bulk τ τA τ' Atoms (fun n => (s n).1) fun n => (s n).2
  have hh := H.bulk_imh_ge hτ h' h1' le_rfl Atoms _ _ fun n _ => hs n
  exact L _ _ _ _ _ _ _ (H.imh_modelDet V hτ le_rfl w0 w1 hh) (V.eta_ge hτ le_rfl)
    (H.bddLaw_imh V hτ hτ1 le_rfl w0 w1 hh)

end Inst

section Thm
variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χ : ℕ → ℝ} {τ₀ C4 cχ τ τA : ℝ} {atoms : ℕ → Finset ℝ}

/-- The comparison property and eventual edge and bulk regularity give averaged
error dominated by `1/(nη)` on the full spectral domain. -/
theorem full_spectrum_of_lemma {ι : ℕ → Type*} {l u : ∀ n, ι n → ℝ} {c : ℝ → ℝ} {N : ℕ}
    (L : ComparisonLemma.{u}) (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hτ : 0 < τ) (hτ1 : τ < 1)
    (hτA : 0 < τA) (hN : 1 ≤ N)
    (hM : ∀ n, N ≤ n → RegularModel (B n) (A n) τ₀ τ (atoms n) (l n) (u n))
    (hb : ∀ n, N ≤ n → ∀ k, RegBulk (B n) (A n) (l n k) (u n k) τ c) :
    SDom μ (fun n (w : DomLab N (ThetaAll τ τA fun n => (atoms n : Set ℝ)) n) ω =>
        ‖mn (B n) (A n) w.1 (Z n ω) - mdet (B n) (A n) w.1‖)
      (fun n w _ => ((n : ℝ) * w.1.im)⁻¹) := by
  have h' : 0 < tauP τ₀ τ τA := tauP_pos H.tau_pos hτ hτA
  by_cases hk : ∃ n, N ≤ n ∧ Nonempty (ι n)
  · obtain ⟨n₀, hn₀, ⟨k₀⟩⟩ := hk
    exact full_spectrum_average H hτ hτ1 hτA hN hM hb
      (greenCover_of_lemma L H hτ hτ1 h' (min_le_right _ _)
        ((hb n₀ hn₀ k₀).pos _ (by positivity)))
  · exact full_spectrum_average (c := fun _ => 1) H hτ hτ1 hτA hN hM
      (fun n hn k => absurd ⟨n, hn, ⟨k⟩⟩ hk)
      (greenCover_of_lemma L H hτ hτ1 h' (min_le_right _ _) one_pos)

end Thm

end AnisotropicLocalLaws
