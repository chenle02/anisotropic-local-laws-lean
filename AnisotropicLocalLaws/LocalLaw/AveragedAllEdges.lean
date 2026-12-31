import AnisotropicLocalLaws.Eigenvalues.NoEigenvalues
import AnisotropicLocalLaws.LocalLaw.AveragedGeneral
import AnisotropicLocalLaws.LocalLaw.EdgeAndBulk
import AnisotropicLocalLaws.Probability.UniformSelection

/-! # Averaged comparison over edges and exterior domains

`GreenExt` and `GreenEdges` state Green function comparison on exterior and edge domains.
`comparison_general_edges` gives a common probability threshold for all admissible edges.
`comparison_general_ext` gives stochastic domination on the exterior domain.
Both conclusions concern matrices satisfying the bounded entry assumptions.
-/

open MeasureTheory Filter Finset
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

/-- Green function comparison on the exterior domain with lower height n⁻¹⁺ᵋ. -/
def GreenExt (p : ℕ → ℕ) (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (A : ∀ n, Matrix (Fin n) (Fin n) ℝ) (Atoms : ℕ → Set ℝ) (τ' τA ε : ℝ) : Prop :=
  GreenComparison.{u} p B A 1 (ThetaExt p B A ε τA τ' Atoms)

/-- Green function comparison for every sequence of edge domains whose nonempty
members correspond to regular edges. -/
def GreenEdges (p : ℕ → ℕ) (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (A : ∀ n, Matrix (Fin n) (Fin n) ℝ) (Atoms : ℕ → Set ℝ) (τ τ' τA ε : ℝ) : Prop :=
  ∀ e : ℕ → ℝ, (∀ n, 1 ≤ n → (edgeStrip ε τ τA τ' Atoms e n).Nonempty →
      ∃ he, IsRegularEdge (B n) (A n) τ (e n) he) →
    GreenComparison.{u} p B A 1 (edgeStrip ε τ τA τ' Atoms e)

section Dom
variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z Zt : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χ χt : ℕ → ℝ} {τ₀ C4 cχ C4t ct ε τ τA τ' : ℝ} {Atoms : ℕ → Set ℝ}

/-- Under edge comparison and the bounded entry assumptions, the averaged error is
controlled by `compErr` with one probability threshold for all regular edges. -/
theorem comparison_general_edges (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (E : SuppEv μ p Zt χt C4t ct)
    (hε0 : 0 < ε) (hετ : ε ≤ τ) (hτ1 : τ < 1) (hτ' : τ' ≤ edgeTau τ₀ τ)
    (G : GreenEdges.{u} p B A Atoms τ τ' τA ε) {ε₀ D : ℝ} (hε₀ : 0 < ε₀) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, ((edgeStrip ε τ τA τ' Atoms (fun _ => x) n).Nonempty →
        ∃ he, IsRegularEdge (B n) (A n) τ x he) →
      ∀ u : DomLab 1 (edgeStrip ε τ τA τ' Atoms fun _ => x) n,
        (μ n).real {ω | (n : ℝ) ^ ε₀ *
            compErr (fun n (u : DomLab 1 (edgeStrip ε τ τA τ' Atoms fun _ => x) n) => u.1)
              (fun n u => (mdet (B n) (A n) u.1).im) (fun n u => gEdge (fun _ => x) n u.1)
              (max 1 (2 * √C4t)) n u <
          ‖mn (B n) (A n) u.1 (Zt n ω) - mdet (B n) (A n) u.1‖} ≤ (n : ℝ) ^ (-D) := by
  have hτ := hε0.trans_le hετ
  refine eventually_forall_of_selection (C := fun _ => ℝ)
    (Adm := fun n x => (edgeStrip ε τ τA τ' Atoms (fun _ => x) n).Nonempty →
      ∃ he, IsRegularEdge (B n) (A n) τ x he) (fun n => ⟨τ⁻¹ + τ' + 1, ?_⟩) fun s hs => ?_
  · rintro ⟨w, hw⟩
    have h1 := (abs_le.mp hw.2.1).2
    have h2 := (abs_le.mp hw.2.2).1
    linarith
  · have hs' : ∀ n, ∃ he, 1 ≤ n → (edgeStrip ε τ τA τ' Atoms s n).Nonempty →
        IsRegularEdge (B n) (A n) τ (s n) he := fun n => by
      by_cases hne : (edgeStrip ε τ τA τ' Atoms s n).Nonempty
      · obtain ⟨he, h⟩ := hs n hne
        exact ⟨he, fun _ _ => h⟩
      · exact ⟨0, fun _ h => absurd h hne⟩
    choose he hR using hs'
    have key := comparison_general_dom (g := gEdge s) (Cg := √(τ' + ε⁻¹))
      (H.strip_modelDet hε0 hετ hτ1.le hτ' le_rfl hR) E (edgeStrip.eta_ge hε0 le_rfl)
      (fun _ _ => Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      (fun _ u => Real.sqrt_le_sqrt (add_le_add u.2.2.2.2 u.2.2.1.2.2.2.1))
      (stripClo_pos hε0 H.tau_pos hτ) (H.strip_im hε0 hετ hτ1.le hτ' le_rfl hR)
      (H.bddLaw_strip hε0 hετ hτ1 hτ' le_rfl hR) (G s fun n _ => hs n)
    exact key ε₀ hε₀ D hD

/-- Exterior Green function comparison and the bounded entry assumptions give
stochastic domination of the averaged error by `compErr`, with separation function one. -/
theorem comparison_general_ext (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (E : SuppEv μ p Zt χt C4t ct)
    (hε0 : 0 < ε) (hε1 : ε < 1) (h' : 0 < τ') (h1' : τ' < 1)
    (G : GreenExt.{u} p B A Atoms τ' τA ε) :
    ODom μ (fun n (u : DomLab 1 (ThetaExt p B A ε τA τ' Atoms) n) ω =>
        mn (B n) (A n) u.1 (Zt n ω) - mdet (B n) (A n) u.1)
      (fun n u _ => compErr (fun n (u : DomLab 1 (ThetaExt p B A ε τA τ' Atoms) n) => u.1)
        (fun n u => (mdet (B n) (A n) u.1).im) (fun _ _ => 1) (max 1 (2 * √C4t)) n u) :=
  comparison_general_dom (g := fun _ _ => 1) (Cg := 1) (H.ext_modelDet hε0 hε1 h' h1') E
    (ThetaExt.eta_ge hε0) (fun _ _ => zero_le_one) zero_le_one (fun _ _ => le_rfl)
    (cm := τ₀ / (τ₀⁻¹ + imhH ε τ₀) ^ 2)
    (by have := H.tau_pos; have := imhH_pos hε0 H.tau_pos; positivity)
    (fun _ u => (H.ext_im hε0 h' u.2.1 u.2.2).1) (H.bddLaw_ext hε0 hε1 h' h1') G

end Dom

end AnisotropicLocalLaws
