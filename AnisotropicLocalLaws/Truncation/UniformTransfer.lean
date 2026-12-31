import AnisotropicLocalLaws.Truncation.UniformTransferCore

/-! # Truncation transfer uniform over models

`transfer_edge_models_uniform` and `transfer_bulk_models_uniform` give common
probability thresholds for regular edge and bulk domains.
`transfer_exterior_models_uniform` treats the exterior domain, and
`transfer_common_models_uniform` treats the full domain under edge and bulk regularity.
All four bounds use scale 1/(n²η) for a fixed admissible truncation level.
-/

open MeasureTheory Filter Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

/-- With fixed standing constants and an admissible truncation level, the sum of
the anisotropic and averaged truncation errors has scale `1/(n²η)` with one threshold
over models, regular edges, spectral points, and deterministic real unit vectors. -/
theorem transfer_edge_models_uniform {τ₀ C4 cχ τ τA τ' δ : ℝ} {r : ℝ → ℝ → ℕ}
    (h0 : 0 < τ₀) (h01 : τ₀ < 1) (hc : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ < 1)
    (hτ' : τ' ≤ edgeTau τ₀ τ) (hδ : 0 < δ) (hδ2 : δ < cχ / 2)
    {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, ModelAt M τ₀ C4 cχ r → ∀ x : ℝ,
      (∃ he, IsRegularEdge M.B M.A τ x he) → ∀ At : Set ℝ,
        ∀ z ∈ ThetaEdgeM n τ τA τ' At x, TransferBound M δ ε D z := by
  have key := model_select_data (C4 := C4) (r := r) h0 h01.le hc (X := ℝ × Set ℝ)
    (τ⁻¹ + τ' + 1, ∅)
    (G := fun n M w => (ThetaEdgeM n τ τA τ' w.2 w.1).Nonempty →
      ∃ he, IsRegularEdge M.B M.A τ w.1 he)
    (P := fun n M w => ∀ z ∈ ThetaEdgeM n τ τA τ' w.2 w.1, TransferBound M δ ε D z)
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
      have a1 := transfer_aniso_strip (τA := τA) (Atoms := fun n => (x n).2)
        (e := fun n => (x n).1) H hτ le_rfl hτ1 hτ' le_rfl hhe hδ hδ2
      have a2 := transfer_avg_strip (τA := τA) (Atoms := fun n => (x n).2)
        (e := fun n => (x n).1) H hτ le_rfl hτ1 hτ' le_rfl hhe hδ hδ2
      have h := transfer_bound_of_seq (s := s) (fun _ _ hw => hw.1.1) a1 a2 hε hD
      filter_upwards [h, eventually_ge_atTop 1] with n hn hn1 z hz
      apply hn hn1 z
      rw [edgeStrip_self]
      exact hz
  filter_upwards [key] with n hn M HM x hx At z hz
  exact hn M (x, At) HM (fun _ => hx) z hz

/-- Truncation transfer at scale `1/(n²η)` has a common threshold over models and
regular bulk components with a positive common interior bound and fixed truncation level. -/
theorem transfer_bulk_models_uniform {τ₀ C4 cχ τ τA τ' c₀ δ : ℝ} {r : ℝ → ℝ → ℕ}
    (h0 : 0 < τ₀) (h01 : τ₀ < 1) (hc : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ < 1)
    (h' : 0 < τ') (h1' : τ' < 1) (hc₀ : 0 < c₀) (hδ : 0 < δ) (hδ2 : δ < cχ / 2)
    {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, ModelAt M τ₀ C4 cχ r →
      ∀ (l u : ℝ) (c : ℝ → ℝ), RegBulk M.B M.A l u τ c → c₀ ≤ c (τ' / 2) →
        ∀ At : Set ℝ, ∀ z ∈ ThetaBulkM n τ τA τ' At l u, TransferBound M δ ε D z := by
  have key := model_select_data (C4 := C4) (r := r) h0 h01.le hc (X := (ℝ × ℝ) × Set ℝ)
    ((0, 0), ∅)
    (G := fun n M w => (ThetaBulkM n τ τA τ' w.2 w.1.1 w.1.2).Nonempty →
      ∃ c : ℝ → ℝ, RegBulk M.B M.A w.1.1 w.1.2 τ c ∧ c₀ ≤ c (τ' / 2))
    (P := fun n M w => ∀ z ∈ ThetaBulkM n τ τA τ' w.2 w.1.1 w.1.2,
      TransferBound M δ ε D z)
    (fun n => by
      rintro ⟨w, hw⟩
      have h1 : (0 : ℝ) + τ' ≤ w.re := hw.2.1
      have h2 : w.re ≤ 0 - τ' := hw.2.2
      linarith)
    fun s x Hs hG => by
      have hC4 : 0 < C4 := lt_of_lt_of_le one_pos ((Hs 1).one_le_C4_of_size h0 le_rfl)
      have H := modelSeq_of_modelAt h0 h01 hC4 hc Hs
      have hR : ∀ n, 1 ≤ n →
          (ThetaBulkN τ τA τ' (fun n => (x n).2) (fun n => (x n).1.1)
            (fun n => (x n).1.2) n).Nonempty →
          ∃ c : ℝ → ℝ, RegBulk (s n).B (s n).A (x n).1.1 (x n).1.2 τ c ∧
            c₀ ≤ c (τ' / 2) := fun n _ hne => hG n hne
      have a1 := transfer_aniso_bulk (τA := τA) (Atoms := fun n => (x n).2)
        H hτ hτ1 h' h1' le_rfl hc₀ hR hδ hδ2
      have a2 := transfer_avg_bulk (τA := τA) (Atoms := fun n => (x n).2)
        H hτ hτ1 h' h1' le_rfl hc₀ hR hδ hδ2
      have h := transfer_bound_of_seq (s := s) (fun _ _ hw => hw.1.1) a1 a2 hε hD
      filter_upwards [h, eventually_ge_atTop 1] with n hn hn1
      exact hn hn1
  filter_upwards [key] with n hn M HM l u c hreg hc0 At z hz
  exact hn M ((l, u), At) HM (fun _ => ⟨c, hreg, hc0⟩) z hz

/-- Under the standing assumptions, exterior truncation transfer at scale `1/(n²η)`
has a common threshold over models, points, and real unit vectors at fixed truncation level. -/
theorem transfer_exterior_models_uniform {τ₀ C4 cχ τ τA τ' δ : ℝ} {r : ℝ → ℝ → ℕ}
    (h0 : 0 < τ₀) (h01 : τ₀ < 1) (hc : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ < 1)
    (h' : 0 < τ') (h1' : τ' < 1) (hδ : 0 < δ) (hδ2 : δ < cχ / 2)
    {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, ModelAt M τ₀ C4 cχ r → ∀ At : Set ℝ,
      ∀ z ∈ ThetaExtM M τ τA τ' At, TransferBound M δ ε D z := by
  have key := model_select_data (C4 := C4) (r := r) h0 h01.le hc (X := Set ℝ) ∅
    (G := fun _ _ _ => True)
    (P := fun n M At => ∀ z ∈ ThetaExtM M τ τA τ' At, TransferBound M δ ε D z)
    (fun _ => trivial)
    fun s x Hs _ => by
      have hC4 : 0 < C4 := lt_of_lt_of_le one_pos ((Hs 1).one_le_C4_of_size h0 le_rfl)
      have H := modelSeq_of_modelAt h0 h01 hC4 hc Hs
      have a1 := transfer_aniso_ext (τA := τA) (Atoms := x) H hτ hτ1 h' h1' hδ hδ2
      have a2 := transfer_avg_ext (τA := τA) (Atoms := x) H hτ hτ1 h' h1' hδ hδ2
      have h := transfer_bound_of_seq (s := s) (fun _ _ hw => hw.1.1) a1 a2 hε hD
      filter_upwards [h, eventually_ge_atTop 1] with n hn hn1
      exact hn hn1
  filter_upwards [key] with n hn M HM At
  exact hn M At HM trivial

/-- With fixed standing constants, a common bulk regularity function, and an
admissible truncation level, transfer at scale `1/(n²η)` has one threshold over models
with regular edges and bulk components on the full domain. -/
theorem transfer_common_models_uniform {τ₀ C4 cχ τ τA δ : ℝ} {r : ℝ → ℝ → ℕ} {c : ℝ → ℝ}
    (h0 : 0 < τ₀) (h01 : τ₀ < 1) (hc : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ < 1)
    (hτA : 0 < τA) (hδ : 0 < δ) (hδ2 : δ < cχ / 2)
    {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, ModelAt M τ₀ C4 cχ r →
      (∀ e : Bool × Fin (detN M.B M.A), ∃ he,
        IsRegularEdge M.B M.A τ (endPt (detL M.B M.A) (detR M.B M.A) e) he) →
      (∀ k, RegBulk M.B M.A (detL M.B M.A k) (detR M.B M.A k) τ c) →
      ∀ z ∈ ThetaAllM M τ τA, TransferBound M δ ε D z := by
  classical
  have h' : 0 < tauP τ₀ τ τA := tauP_pos h0 hτ hτA
  have hT : tauP τ₀ τ τA ≤ edgeTau τ₀ τ := min_le_right _ _
  have h1' : tauP τ₀ τ τA < 1 := (hT.trans (edgeTau_le h0 hτ hτ1.le)).trans_lt hτ1
  let c₀ : ℝ := if 0 < c (tauP τ₀ τ τA / 2) then c (tauP τ₀ τ τA / 2) else 1
  have hc₀ : 0 < c₀ := by
    dsimp [c₀]
    split_ifs with h
    · exact h
    · exact one_pos
  filter_upwards [transfer_exterior_models_uniform (C4 := C4) (r := r) (τA := τA)
      h0 h01 hc hτ hτ1 h' h1' hδ hδ2 hε hD,
    transfer_edge_models_uniform (C4 := C4) (r := r) (τA := τA)
      h0 h01 hc hτ hτ1 hT hδ hδ2 hε hD,
    transfer_bulk_models_uniform (C4 := C4) (r := r) (τA := τA)
      h0 h01 hc hτ hτ1 h' h1' hc₀ hδ hδ2 hε hD,
    eventually_ge_atTop 1] with n a1 a2 a3 hn1 M HM hR hb z hz
  have RM := HM.regularModel_det h0 h01.le hτ hτ1.le hn1 hR
  rcases RM.cover (min_le_left _ _) (fun γ hγ => hz.2.2.2.2 γ (Finset.mem_coe.mpr hγ)) with
    hE | ⟨e, he⟩ | ⟨k, hk⟩
  · exact a1 M HM _ z ⟨hz, hE⟩
  · exact a2 M HM _ (hR e) _ z ⟨hz, he⟩
  · have hpos : 0 < c (tauP τ₀ τ τA / 2) := (hb k).pos _ (half_pos h')
    have hcle : c₀ ≤ c (tauP τ₀ τ τA / 2) := by simp [c₀, hpos]
    exact a3 M HM _ _ c (hb k) hcle _ z ⟨hz, hk⟩

end AnisotropicLocalLaws
