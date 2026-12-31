import AnisotropicLocalLaws.LocalLaw.AveragedAllEdges
import AnisotropicLocalLaws.LocalLaw.BulkUniformInComponent

/-! # Full-domain laws from exterior, edge, and bulk estimates

`RegularModel.cover` covers real spectral parameters by exterior, edge, and bulk regions.
`GreenCover` records comparison on these regions.
`full_spectrum_aniso` gives the anisotropic local law on the full domain.
`full_spectrum_average` gives averaged scale 1/(nη) under the comparison assumptions.
-/

open MeasureTheory Filter Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

/-- A real point separated from the atoms is either separated from the support,
within τ′ of an interval endpoint, or at least τ′ inside an interval component. -/
theorem RegularModel.cover {p n : ℕ} {B : Matrix (Fin p) (Fin p) ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    {τ₀ τ τA τ' : ℝ} {atoms : Finset ℝ} {ι : Type*} {l u : ι → ℝ}
    (H : RegularModel B A τ₀ τ atoms l u) (h' : τ' ≤ τA) {E : ℝ} (hE : ∀ γ ∈ atoms, τA ≤ |E - γ|) :
    (∀ x ∈ (detLaw B A).support, τ' ≤ |E - x|) ∨ (∃ e : Bool × ι, |E - endPt l u e| ≤ τ') ∨
      ∃ k, l k + τ' ≤ E ∧ E ≤ u k - τ' := by
  by_cases h : ∀ x ∈ (detLaw B A).support, τ' ≤ |E - x|
  · exact Or.inl h
  refine Or.inr ?_
  push Not at h
  obtain ⟨x, hx, hd⟩ := h
  rw [H.supp_eq] at hx
  rcases hx with hx | hx
  · linarith [hE x (Finset.mem_coe.mp hx)]
  obtain ⟨k, hk1, hk2⟩ := mem_iUnion.mp hx
  obtain ⟨d1, d2⟩ := abs_lt.mp hd
  by_cases h1 : E < l k + τ'
  · exact Or.inl ⟨(false, k), abs_le.mpr ⟨by change -τ' ≤ E - l k; linarith,
      by change E - l k ≤ τ'; linarith⟩⟩
  by_cases h2 : u k - τ' < E
  · exact Or.inl ⟨(true, k), abs_le.mpr ⟨by change -τ' ≤ E - u k; linarith,
      by change E - u k ≤ τ'; linarith⟩⟩
  exact Or.inr ⟨k, not_lt.mp h1, not_lt.mp h2⟩

section Law
variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χ : ℕ → ℝ} {τ₀ C4 cχ τ τA τ' : ℝ} {Atoms : ℕ → Set ℝ}

/-- `x` is a regular edge with parameter `τ`, or `Θ^edge_x(τ, τ', n)` has no point. -/
def EdgeAdm {p : ℕ → ℕ} (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (A : ∀ n, Matrix (Fin n) (Fin n) ℝ) (Atoms : ℕ → Set ℝ) (τ τA τ' : ℝ) (n : ℕ) (x : ℝ) : Prop :=
  (edgeStrip τ τ τA τ' Atoms (fun _ => x) n).Nonempty → ∃ he, IsRegularEdge (B n) (A n) τ x he

omit [∀ n, MeasurableSpace (Ω n)] in
theorem edgeAdm_fill (n : ℕ) : ∃ x, EdgeAdm B A Atoms τ τA τ' n x := by
  refine ⟨τ⁻¹ + τ' + 1, ?_⟩
  rintro ⟨w, hw⟩
  have h1 := (abs_le.mp hw.2.1).2
  have h2 := (abs_le.mp hw.2.2).1
  linarith

omit [∀ n, MeasurableSpace (Ω n)] in
theorem edgeAdm_choose {s : ℕ → ℝ} (hs : ∀ n, EdgeAdm B A Atoms τ τA τ' n (s n)) :
    ∃ he : ℕ → ℝ, ∀ n, 1 ≤ n → (edgeStrip τ τ τA τ' Atoms s n).Nonempty →
      IsRegularEdge (B n) (A n) τ (s n) (he n) := by
  have hs' : ∀ n, ∃ he, 1 ≤ n → (edgeStrip τ τ τA τ' Atoms s n).Nonempty →
      IsRegularEdge (B n) (A n) τ (s n) he := fun n => by
    by_cases hne : (edgeStrip τ τ τA τ' Atoms s n).Nonempty
    · obtain ⟨he, h⟩ := hs n hne
      exact ⟨he, fun _ _ => h⟩
    · exact ⟨0, fun _ h => absurd h hne⟩
  choose he hR using hs'
  exact ⟨he, hR⟩

/-- The anisotropic local law has a common probability threshold over all regular edges. -/
theorem main_edge_aniso_uniform (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hτ : 0 < τ) (hτ1 : τ < 1)
    (hτ' : τ' ≤ edgeTau τ₀ τ) {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, EdgeAdm B A Atoms τ τA τ' n x →
      ∀ w : DomLab 1 (edgeStrip τ τ τA τ' Atoms fun _ => x) n × (Ix p n → ℝ) × (Ix p n → ℝ),
        (μ n).real {ω | (n : ℝ) ^ ε * ((χ n +
            PsiT (fun n (u : DomLab 1 (edgeStrip τ τ τA τ' Atoms fun _ => x) n) => u.1)
              (fun n u => (mdet (B n) (A n) u.1).im) n w.1) *
            (√(∑ a, w.2.1 a ^ 2) * √(∑ a, w.2.2 a ^ 2))) <
          ‖(fun a => (w.2.1 a : ℂ)) ⬝ᵥ (Jmat (B n) (A n) w.1.1 (Z n ω) -
            Pimat (B n) (A n) w.1.1 (mdet (B n) (A n) w.1.1)).mulVec
              (fun a => (w.2.2 a : ℂ))‖} ≤ (n : ℝ) ^ (-D) :=
  eventually_forall_of_selection (C := fun _ => ℝ) (Adm := fun n x => EdgeAdm B A Atoms τ τA τ' n x)
    edgeAdm_fill fun s hs => by
      obtain ⟨he, hR⟩ := edgeAdm_choose hs
      exact (main_strip_law H hτ le_rfl hτ1 hτ' le_rfl hR).2 ε hε D hD

/-- Edge Green function comparison gives a common probability threshold for the
averaged local law over all regular edges. -/
theorem main_edge_average_uniform (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hτ : 0 < τ) (hτ1 : τ < 1)
    (hτ' : τ' ≤ edgeTau τ₀ τ) (G : GreenEdges.{u} p B A Atoms τ τ' τA τ)
    {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, EdgeAdm B A Atoms τ τA τ' n x →
      ∀ w : DomLab 1 (edgeStrip τ τ τA τ' Atoms fun _ => x) n,
        (μ n).real {ω | (n : ℝ) ^ ε * ((n : ℝ) * w.1.im)⁻¹ <
          ‖mn (B n) (A n) w.1 (Z n ω) - mdet (B n) (A n) w.1‖} ≤ (n : ℝ) ^ (-D) :=
  eventually_forall_of_selection (C := fun _ => ℝ) (Adm := fun n x => EdgeAdm B A Atoms τ τA τ' n x)
    edgeAdm_fill fun s hs => by
      obtain ⟨he, hR⟩ := edgeAdm_choose hs
      exact main_strip_average H hτ le_rfl hτ1 hτ' le_rfl hR (G s fun n _ => hs n) ε hε D hD

/-- Green function comparison on the exterior domain, every regular edge sequence,
and every regular bulk sequence with a common positive interior bound. -/
structure GreenCover (p : ℕ → ℕ) (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (A : ∀ n, Matrix (Fin n) (Fin n) ℝ) (Atoms : ℕ → Set ℝ) (τ τ' τA c₀ : ℝ) : Prop where
  ext : GreenExt.{u} p B A Atoms τ' τA τ
  edge : GreenEdges.{u} p B A Atoms τ τ' τA τ
  bulk : ∀ s : ℕ → ℝ × ℝ, (∀ n, BulkAdm B A Atoms τ τA τ' c₀ n (s n)) →
    GreenComparison.{u} p B A 1 (ThetaBulkN τ τA τ' Atoms (fun n => (s n).1) fun n => (s n).2)

variable {atoms : ℕ → Finset ℝ} {ι : ℕ → Type*} {l u : ∀ n, ι n → ℝ} {c : ℝ → ℝ} {N : ℕ}

/-- The standing assumptions and eventual edge and bulk regularity give anisotropic
scale χ + Ψ on the full domain, with a common bulk regularity function. -/
theorem full_spectrum_aniso (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hτ : 0 < τ) (hτ1 : τ < 1)
    (hτA : 0 < τA) (hN : 1 ≤ N)
    (hM : ∀ n, N ≤ n → RegularModel (B n) (A n) τ₀ τ (atoms n) (l n) (u n))
    (hb : ∀ n, N ≤ n → ∀ k, RegBulk (B n) (A n) (l n k) (u n k) τ c) :
    ODomMat μ (fun n (w : DomLab N (ThetaAll τ τA fun n => (atoms n : Set ℝ)) n) ω =>
        Jmat (B n) (A n) w.1 (Z n ω) - Pimat (B n) (A n) w.1 (mdet (B n) (A n) w.1))
      (fun n w _ => χ n + PsiT (fun n (w : DomLab N (ThetaAll τ τA fun n => (atoms n : Set ℝ)) n) =>
        w.1) (fun n w => (mdet (B n) (A n) w.1).im) n w) := by
  have h' : 0 < tauP τ₀ τ τA := tauP_pos H.tau_pos hτ hτA
  have hT : tauP τ₀ τ τA ≤ edgeTau τ₀ τ := min_le_right _ _
  have h1' : tauP τ₀ τ τA < 1 := (hT.trans (edgeTau_le H.tau_pos hτ hτ1.le)).trans_lt hτ1
  intro ε hε D hD
  by_cases hk : ∃ n, N ≤ n ∧ Nonempty (ι n)
  · obtain ⟨n₀, hn₀, ⟨k₀⟩⟩ := hk
    have hc : 0 < c (tauP τ₀ τ τA / 2) := (hb n₀ hn₀ k₀).pos _ (by positivity)
    filter_upwards [(local_law_exterior (τA := τA) (Atoms := fun n => (atoms n : Set ℝ)) H hτ hτ1 h'
        h1').2 ε hε D hD,
      main_edge_aniso_uniform (τA := τA) (Atoms := fun n => (atoms n : Set ℝ)) H hτ hτ1 hT hε hD,
      main_bulk_aniso_uniform (τA := τA) (Atoms := fun n => (atoms n : Set ℝ)) H hτ hτ1 h' h1' hc
        hε hD] with n h1 h2 h3 w
    obtain ⟨⟨z, hn, hz⟩, v⟩ := w
    rcases (hM n hn).cover (min_le_left _ _) (fun γ hγ => hz.2.2.2.2 γ (Finset.mem_coe.mpr hγ)) with
      hE | ⟨e, he⟩ | ⟨k, hk⟩
    · exact h1 (⟨z, hN.trans hn, hz, hE⟩, v)
    · exact h2 (endPt (l n) (u n) e) (fun _ => (hM n hn).regular e)
        (⟨z, hN.trans hn, hz, hz.2.1, he⟩, v)
    · exact h3 (l n k, u n k) (fun _ => ⟨c, hb n hn k, le_rfl⟩) (⟨z, hN.trans hn, hz, hk⟩, v)
  · filter_upwards [(local_law_exterior (τA := τA) (Atoms := fun n => (atoms n : Set ℝ)) H hτ hτ1 h'
        h1').2 ε hε D hD] with n h1 w
    obtain ⟨⟨z, hn, hz⟩, v⟩ := w
    rcases (hM n hn).cover (min_le_left _ _) (fun γ hγ => hz.2.2.2.2 γ (Finset.mem_coe.mpr hγ)) with
      hE | ⟨e, -⟩ | ⟨k, -⟩
    · exact h1 (⟨z, hN.trans hn, hz, hE⟩, v)
    · exact absurd ⟨n, hn, ⟨e.2⟩⟩ hk
    · exact absurd ⟨n, hn, ⟨k⟩⟩ hk

/-- The standing assumptions, eventual edge and bulk regularity, and comparison on
the covering subdomains give averaged scale `1/(nη)` on the full domain. -/
theorem full_spectrum_average (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hτ : 0 < τ) (hτ1 : τ < 1)
    (hτA : 0 < τA) (hN : 1 ≤ N)
    (hM : ∀ n, N ≤ n → RegularModel (B n) (A n) τ₀ τ (atoms n) (l n) (u n))
    (hb : ∀ n, N ≤ n → ∀ k, RegBulk (B n) (A n) (l n k) (u n k) τ c)
    (G : GreenCover.{u} p B A (fun n => (atoms n : Set ℝ)) τ (tauP τ₀ τ τA) τA
      (c (tauP τ₀ τ τA / 2))) :
    SDom μ (fun n (w : DomLab N (ThetaAll τ τA fun n => (atoms n : Set ℝ)) n) ω =>
        ‖mn (B n) (A n) w.1 (Z n ω) - mdet (B n) (A n) w.1‖)
      (fun n w _ => ((n : ℝ) * w.1.im)⁻¹) := by
  have h' : 0 < tauP τ₀ τ τA := tauP_pos H.tau_pos hτ hτA
  have hT : tauP τ₀ τ τA ≤ edgeTau τ₀ τ := min_le_right _ _
  have h1' : tauP τ₀ τ τA < 1 := (hT.trans (edgeTau_le H.tau_pos hτ hτ1.le)).trans_lt hτ1
  intro ε hε D hD
  by_cases hk : ∃ n, N ≤ n ∧ Nonempty (ι n)
  · obtain ⟨n₀, hn₀, ⟨k₀⟩⟩ := hk
    have hc : 0 < c (tauP τ₀ τ τA / 2) := (hb n₀ hn₀ k₀).pos _ (by positivity)
    filter_upwards [local_law_exterior_average H hτ hτ1 h' h1' G.ext ε hε D hD,
      main_edge_average_uniform H hτ hτ1 hT G.edge hε hD,
      main_bulk_average_uniform H hτ hτ1 h' h1' hc G.bulk hε hD] with n h1 h2 h3 w
    obtain ⟨z, hn, hz⟩ := w
    rcases (hM n hn).cover (min_le_left _ _) (fun γ hγ => hz.2.2.2.2 γ (Finset.mem_coe.mpr hγ)) with
      hE | ⟨e, he⟩ | ⟨k, hk⟩
    · exact h1 ⟨z, hN.trans hn, hz, hE⟩
    · exact h2 (endPt (l n) (u n) e) (fun _ => (hM n hn).regular e) ⟨z, hN.trans hn, hz, hz.2.1, he⟩
    · exact h3 (l n k, u n k) (fun _ => ⟨c, hb n hn k, le_rfl⟩) ⟨z, hN.trans hn, hz, hk⟩
  · filter_upwards [local_law_exterior_average H hτ hτ1 h' h1' G.ext ε hε D hD] with n h1 w
    obtain ⟨z, hn, hz⟩ := w
    rcases (hM n hn).cover (min_le_left _ _) (fun γ hγ => hz.2.2.2.2 γ (Finset.mem_coe.mpr hγ)) with
      hE | ⟨e, -⟩ | ⟨k, -⟩
    · exact h1 ⟨z, hN.trans hn, hz, hE⟩
    · exact absurd ⟨n, hn, ⟨e.2⟩⟩ hk
    · exact absurd ⟨n, hn, ⟨k⟩⟩ hk

end Law

end AnisotropicLocalLaws
