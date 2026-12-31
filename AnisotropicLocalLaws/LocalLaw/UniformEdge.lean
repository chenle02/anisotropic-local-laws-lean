import AnisotropicLocalLaws.LocalLaw.UniformCore

/-! # Local laws uniform over models and regular edges

`edge_uniform` gives one probability threshold for both local laws over all
admissible models, regular edges, spectral points, and excluded atom sets.
`edge_usdom` expresses this as uniform stochastic domination.
`edge_uniform_exists` chooses a positive radius using only τ₀ and τ.
-/

open MeasureTheory Filter Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

/-- With fixed standing constants and edge radius at most `edgeTau τ₀ τ`, both local
laws have a common probability threshold over models, regular edges, and domain points. -/
theorem edge_uniform {τ₀ C4 cχ τ τA τ' : ℝ} {r : ℝ → ℝ → ℕ} (h0 : 0 < τ₀) (h01 : τ₀ < 1)
    (hc : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ < 1) (hτ' : τ' ≤ edgeTau τ₀ τ) {ε D : ℝ} (hε : 0 < ε)
    (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, ModelAt M τ₀ C4 cχ r → ∀ x : ℝ,
      (∃ he, IsRegularEdge M.B M.A τ x he) → ∀ At : Set ℝ, ∀ z ∈ ThetaEdgeM n τ τA τ' At x,
        BothLaws M ε D z := by
  have key := model_select_data (C4 := C4) (r := r) h0 h01.le hc (X := ℝ × Set ℝ)
    (τ⁻¹ + τ' + 1, ∅)
    (G := fun n M w => (ThetaEdgeM n τ τA τ' w.2 w.1).Nonempty →
      ∃ he, IsRegularEdge M.B M.A τ w.1 he)
    (P := fun n M w => ∀ z ∈ ThetaEdgeM n τ τA τ' w.2 w.1, BothLaws M ε D z)
    (fun n => by
      rintro ⟨w, hw⟩
      have h1 : w.re ≤ τ⁻¹ := (abs_le.mp hw.1.2.1).2
      have h2 : -τ' ≤ w.re - (τ⁻¹ + τ' + 1) := (abs_le.mp hw.2).1
      linarith)
    fun s x Hs hG => by
      have hC4 : 0 < C4 := lt_of_lt_of_le one_pos ((Hs 1).one_le_C4_of_size h0 le_rfl)
      have H := modelSeq_of_modelAt h0 h01 hC4 hc Hs
      have hR : ∀ n, ∃ he, 1 ≤ n →
          (edgeStrip τ τ τA τ' (fun n => (x n).2) (fun n => (x n).1) n).Nonempty →
          IsRegularEdge (s n).B (s n).A τ (x n).1 he := fun n => by
        by_cases hne : (edgeStrip τ τ τA τ' (fun n => (x n).2) (fun n => (x n).1) n).Nonempty
        · have hne' : (ThetaEdgeN τ τA τ' (fun n => (x n).2) (fun n => (x n).1) n).Nonempty := by
            rw [← edgeStrip_self]; exact hne
          obtain ⟨he, h⟩ := hG n hne'
          exact ⟨he, fun _ _ => h⟩
        · exact ⟨0, fun _ h => absurd h hne⟩
      choose he hhe using hR
      have a1 := (main_strip_law (τA := τA) (Atoms := fun n => (x n).2) (e := fun n => (x n).1)
        H hτ le_rfl hτ1 hτ' le_rfl hhe).2
      have a2 := strip_average (τA := τA) (Atoms := fun n => (x n).2) (e := fun n => (x n).1)
        H hτ le_rfl hτ1 hτ' le_rfl hhe
      filter_upwards [bothLaws_of_seq (s := s) a1 a2 hε hD, eventually_ge_atTop 1] with n hn hn1
      intro z hz
      refine hn hn1 z ?_
      rw [edgeStrip_self]
      exact hz
  filter_upwards [key] with n hn M HM x hx At z hz
  exact hn M (x, At) HM (fun _ => hx) z hz

/-- Both local laws hold as uniform stochastic domination over models, regular edges,
excluded atom sets, domain points, and real vectors. -/
theorem edge_usdom {τ₀ C4 cχ τ τA τ' : ℝ} {r : ℝ → ℝ → ℕ} (h0 : 0 < τ₀) (h01 : τ₀ < 1)
    (hc : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ < 1) (hτ' : τ' ≤ edgeTau τ₀ τ) :
    ULaws.{u} (fun _ M => ModelAt M τ₀ C4 cχ r)
      (fun _ M (w : ℝ × Set ℝ) => ∃ he, IsRegularEdge M.B M.A τ w.1 he)
      (fun n _ w => ThetaEdgeM n τ τA τ' w.2 w.1) :=
  uLaws_iff.mpr fun _ hε _ hD => by
    filter_upwards [edge_uniform (C4 := C4) (r := r) (τA := τA) h0 h01 hc hτ hτ1 hτ' hε hD]
      with n hn M HM w hw
    exact hn M HM w.1 hw w.2

/-- A positive radius depending only on τ₀ and τ gives both local laws uniformly
over admissible models and their regular edges for every choice of the other constants. -/
theorem edge_uniform_exists {τ₀ τ : ℝ} (h0 : 0 < τ₀) (h01 : τ₀ < 1) (hτ : 0 < τ) (hτ1 : τ < 1) :
    ∃ τ' : ℝ, 0 < τ' ∧ ∀ {C4 cχ τA : ℝ} {r : ℝ → ℝ → ℕ}, 0 < cχ →
      ULaws.{u} (fun _ M => ModelAt M τ₀ C4 cχ r)
        (fun _ M (w : ℝ × Set ℝ) => ∃ he, IsRegularEdge M.B M.A τ w.1 he)
        (fun n _ w => ThetaEdgeM n τ τA τ' w.2 w.1) :=
  ⟨edgeTau τ₀ τ, edgeTau_pos h0 hτ, fun hc => edge_usdom h0 h01 hc hτ hτ1 le_rfl⟩

end AnisotropicLocalLaws
