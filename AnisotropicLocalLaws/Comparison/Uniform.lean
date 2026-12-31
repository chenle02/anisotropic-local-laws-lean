import AnisotropicLocalLaws.Comparison.TestInputs

/-! # Comparison thresholds uniform over models and domains

`comparison_uniform_select` converts sequencewise comparison into common finite-size thresholds.
`comparison_uniform` gives one threshold for exterior, regular edge, and regular bulk domains.
The reference error assumptions use fixed threshold functions.
-/

open MeasureTheory Filter Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u v

namespace AnisotropicLocalLaws

/-- Sequencewise comparison on selected subdomains gives a threshold shared by all
finite-size models, reference ensembles, and points with the stated fixed thresholds. -/
theorem comparison_uniform_select {τ₀ C4 cχ Cm : ℝ} {r : ℝ → ℝ → ℕ}
    {r₀ : ℝ → ℕ} {rJ rK : ℝ → ℝ → ℕ}
    (h0 : 0 < τ₀) (h01 : τ₀ < 1) (hc : 0 < cχ) (hCm : 1 ≤ Cm)
    {X : Type v} (x₀ : X) (V : ∀ n, RowModel.{u} n → X → Set ℂ)
    (R : ∀ n, RowModel.{u} n → X → Prop) (fill : ∀ n, R n (radModel n) x₀)
    (seq : ∀ (s : ∀ n, RowModel.{u} n) (x : ℕ → X) (S : ℕ → Set ℂ),
      (∀ n, ModelAt (s n) τ₀ C4 cχ r) → (∀ n, R n (s n) (x n)) →
      (∀ n, S n ⊆ V n (s n) (x n)) →
      GreenComparisonTest.{u} (fun n => (s n).p) (fun n => (s n).B) (fun n => (s n).A) 1 S)
    (ℓ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (M : RowModel.{u} n) (T : ComparisonTest) (x : X),
      ModelAt M τ₀ C4 cχ r → ComparisonInputAt M T C4 Cm r₀ rJ rK → R n M x →
      T.S ⊆ V n M x → ∀ z ∈ T.S, ComparisonMomentAt M T ε ℓ z := by
  by_cases hC : 1 ≤ C4 ∧ cχ ≤ 1 / 2
  · have key := model_select_data (C4 := C4) (r := r) h0 h01.le hc
      (X := ComparisonTest × X) (signComparisonTest, x₀)
      (G := fun n M w => ComparisonInputAt M w.1 C4 Cm r₀ rJ rK ∧
        R n M w.2 ∧ w.1.S ⊆ V n M w.2)
      (P := fun _ M w => ∀ z ∈ w.1.S, ComparisonMomentAt M w.1 ε ℓ z)
      (fun n => ⟨signComparisonTest_input hC.1 hCm r₀ rJ rK n, fill n, Set.empty_subset _⟩)
      fun s x Hs hG =>
        comparison_of_inputs (hC.1.trans' zero_le_one) hc hCm Hs (fun n => (hG n).1)
          (seq s (fun n => (x n).2) (fun n => (x n).1.S) Hs
            (fun n => (hG n).2.1) (fun n => (hG n).2.2)) ℓ hε
    filter_upwards [key] with n hn M T x HM HT hR hS
    exact hn M (T, x) HM ⟨HT, hR, hS⟩
  · filter_upwards [eventually_ge_atTop 2] with n hn M T x HM _ _ _
    exact absurd ⟨HM.one_le_C4_of_size h0 (by omega), HM.c_le_of_size hn⟩ hC

/-- An exterior comparison threshold shared by all admissible models and reference ensembles. -/
theorem comparison_uniform_ext {τ₀ C4 cχ Cm τ τA τ' : ℝ} {r : ℝ → ℝ → ℕ}
    {r₀ : ℝ → ℕ} {rJ rK : ℝ → ℝ → ℕ}
    (h0 : 0 < τ₀) (h01 : τ₀ < 1) (hc : 0 < cχ) (hCm : 1 ≤ Cm)
    (hτ : 0 < τ) (hτ1 : τ < 1) (h' : 0 < τ') (h1' : τ' < 1)
    (ℓ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (M : RowModel.{u} n) (T : ComparisonTest),
      ModelAt M τ₀ C4 cχ r → ComparisonInputAt M T C4 Cm r₀ rJ rK → ∀ At : Set ℝ,
      T.S ⊆ ThetaExtM M τ τA τ' At → ∀ z ∈ T.S, ComparisonMomentAt M T ε ℓ z := by
  have key := comparison_uniform_select (C4 := C4) (r := r) (r₀ := r₀) (rJ := rJ) (rK := rK) h0 h01 hc hCm (∅ : Set ℝ)
    (fun _ M At => ThetaExtM M τ τA τ' At) (fun _ _ _ => True) (fun _ => trivial)
    (fun s x S Hs _ hS => by
      have hC4 : 0 < C4 := lt_of_lt_of_le one_pos ((Hs 1).one_le_C4_of_size h0 le_rfl)
      have H := modelSeq_of_modelAt h0 h01 hC4 hc Hs
      exact greenComparison_testFunction (greenComparison_subdomain
        (H.ext_modelDet hτ hτ1 h' h1') (ThetaExt.eta_ge hτ)
        (H.bddLaw_ext hτ hτ1 h' h1') le_rfl (fun n _ => hS n))) ℓ hε
  filter_upwards [key] with n hn M T HM HT At hS
  exact hn M T At HM HT trivial hS

/-- A comparison threshold shared by admissible models, regular edges,
and reference ensembles. -/
theorem comparison_uniform_edge {τ₀ C4 cχ Cm τ τA τ' : ℝ} {r : ℝ → ℝ → ℕ}
    {r₀ : ℝ → ℕ} {rJ rK : ℝ → ℝ → ℕ}
    (h0 : 0 < τ₀) (h01 : τ₀ < 1) (hc : 0 < cχ) (hCm : 1 ≤ Cm)
    (hτ : 0 < τ) (hτ1 : τ < 1) (hτ' : τ' ≤ edgeTau τ₀ τ)
    (ℓ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (M : RowModel.{u} n) (T : ComparisonTest),
      ModelAt M τ₀ C4 cχ r → ComparisonInputAt M T C4 Cm r₀ rJ rK → ∀ x : ℝ,
      (∃ he, IsRegularEdge M.B M.A τ x he) → ∀ At : Set ℝ,
      T.S ⊆ ThetaEdgeM n τ τA τ' At x → ∀ z ∈ T.S, ComparisonMomentAt M T ε ℓ z := by
  have key := comparison_uniform_select (C4 := C4) (r := r) (r₀ := r₀) (rJ := rJ) (rK := rK) h0 h01 hc hCm (τ⁻¹ + τ' + 1, (∅ : Set ℝ))
    (fun n _ (w : ℝ × Set ℝ) => ThetaEdgeM n τ τA τ' w.2 w.1)
    (fun n M w => (ThetaEdgeM n τ τA τ' w.2 w.1).Nonempty →
      ∃ he, IsRegularEdge M.B M.A τ w.1 he)
    (fun n => by
      rintro ⟨w, hw⟩
      have h1 := (abs_le.mp hw.1.2.1).2
      have h2 := (abs_le.mp hw.2).1
      linarith)
    (fun s x S Hs hR hS => by
      have hC4 : 0 < C4 := lt_of_lt_of_le one_pos ((Hs 1).one_le_C4_of_size h0 le_rfl)
      have H := modelSeq_of_modelAt h0 h01 hC4 hc Hs
      have hs : ∀ n, ∃ he, 1 ≤ n →
          (edgeStrip τ τ τA τ' (fun n => (x n).2) (fun n => (x n).1) n).Nonempty →
          IsRegularEdge (s n).B (s n).A τ (x n).1 he := fun n => by
        by_cases h : (ThetaEdgeM n τ τA τ' (x n).2 (x n).1).Nonempty
        · obtain ⟨he, hh⟩ := hR n h
          exact ⟨he, fun _ _ => hh⟩
        · exact ⟨0, fun _ hh => (h (by simpa only [edgeStrip_self, ThetaEdgeM, ThetaEdgeN, ThetaAll] using hh)).elim⟩
      choose he hhe using hs
      exact greenComparison_testFunction (greenComparison_subdomain
        (H.strip_modelDet hτ le_rfl hτ1.le hτ' le_rfl hhe)
        (edgeStrip.eta_ge hτ le_rfl) (H.bddLaw_strip hτ le_rfl hτ1 hτ' le_rfl hhe)
        le_rfl (fun n _ => by simpa only [edgeStrip_self, ThetaEdgeM, ThetaEdgeN, ThetaAll] using hS n))) ℓ hε
  filter_upwards [key] with n hn M T HM HT x hx At hS
  exact hn M T (x, At) HM HT (fun _ => hx) hS

/-- A comparison threshold shared by regular bulk components with a fixed positive lower bound. -/
theorem comparison_uniform_bulk {τ₀ C4 cχ Cm τ τA τ' c₀ : ℝ} {r : ℝ → ℝ → ℕ}
    {r₀ : ℝ → ℕ} {rJ rK : ℝ → ℝ → ℕ}
    (h0 : 0 < τ₀) (h01 : τ₀ < 1) (hc : 0 < cχ) (hCm : 1 ≤ Cm)
    (hτ : 0 < τ) (hτ1 : τ < 1) (h' : 0 < τ') (h1' : τ' < 1) (hc₀ : 0 < c₀)
    (ℓ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (M : RowModel.{u} n) (T : ComparisonTest),
      ModelAt M τ₀ C4 cχ r → ComparisonInputAt M T C4 Cm r₀ rJ rK → ∀ (l u : ℝ) (c : ℝ → ℝ),
      RegBulk M.B M.A l u τ c → c₀ ≤ c (τ' / 2) → ∀ At : Set ℝ,
      T.S ⊆ ThetaBulkM n τ τA τ' At l u → ∀ z ∈ T.S, ComparisonMomentAt M T ε ℓ z := by
  have key := comparison_uniform_select (C4 := C4) (r := r) (r₀ := r₀) (rJ := rJ) (rK := rK) h0 h01 hc hCm (((0, 0), ∅) : (ℝ × ℝ) × Set ℝ)
    (fun n _ w => ThetaBulkM n τ τA τ' w.2 w.1.1 w.1.2)
    (fun n M w => (ThetaBulkM n τ τA τ' w.2 w.1.1 w.1.2).Nonempty →
      ∃ c : ℝ → ℝ, RegBulk M.B M.A w.1.1 w.1.2 τ c ∧ c₀ ≤ c (τ' / 2))
    (fun n => by
      rintro ⟨w, hw⟩
      have h1 : (0 : ℝ) + τ' ≤ w.re := hw.2.1
      have h2 : w.re ≤ 0 - τ' := hw.2.2
      linarith)
    (fun s x S Hs hR hS => by
      have hC4 : 0 < C4 := lt_of_lt_of_le one_pos ((Hs 1).one_le_C4_of_size h0 le_rfl)
      have H := modelSeq_of_modelAt h0 h01 hC4 hc Hs
      obtain ⟨w0, w1⟩ := bulkOm_mem hc₀ h' h1'
      have V := vertDom_bulk τ τA τ' (fun n => (x n).2)
        (fun n => (x n).1.1) (fun n => (x n).1.2)
      have hh := H.bulk_imh_ge hτ h' h1' (N := 1) le_rfl (fun n => (x n).2)
        (fun n => (x n).1.1) (fun n => (x n).1.2) (fun n _ => hR n)
      exact greenComparison_testFunction (greenComparison_subdomain
        (H.imh_modelDet V hτ le_rfl w0 w1 hh) (V.eta_ge hτ le_rfl)
        (H.bddLaw_imh V hτ hτ1 le_rfl w0 w1 hh) le_rfl (fun n _ => hS n))) ℓ hε
  filter_upwards [key] with n hn M T HM HT l u c hR hc0 At hS
  exact hn M T ((l, u), At) HM HT (fun _ => ⟨c, hR, hc0⟩) hS

/-- One comparison threshold works across the exterior, regular edge, and regular bulk
domains for models and reference ensembles with the fixed hypothesis thresholds. -/
theorem comparison_uniform {τ₀ C4 cχ Cm τ τA τ' c₀ : ℝ} {r : ℝ → ℝ → ℕ}
    {r₀ : ℝ → ℕ} {rJ rK : ℝ → ℝ → ℕ}
    (h0 : 0 < τ₀) (h01 : τ₀ < 1) (hc : 0 < cχ) (hCm : 1 ≤ Cm)
    (hτ : 0 < τ) (hτ1 : τ < 1) (h' : 0 < τ') (h1' : τ' < 1)
    (hτ' : τ' ≤ edgeTau τ₀ τ) (hc₀ : 0 < c₀) (ℓ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (M : RowModel.{u} n) (T : ComparisonTest),
      ModelAt M τ₀ C4 cχ r → ComparisonInputAt M T C4 Cm r₀ rJ rK →
      (∀ At : Set ℝ, T.S ⊆ ThetaExtM M τ τA τ' At →
        ∀ z ∈ T.S, ComparisonMomentAt M T ε ℓ z) ∧
      (∀ x : ℝ, (∃ he, IsRegularEdge M.B M.A τ x he) → ∀ At : Set ℝ,
        T.S ⊆ ThetaEdgeM n τ τA τ' At x → ∀ z ∈ T.S, ComparisonMomentAt M T ε ℓ z) ∧
      (∀ (l u : ℝ) (c : ℝ → ℝ), RegBulk M.B M.A l u τ c → c₀ ≤ c (τ' / 2) →
        ∀ At : Set ℝ, T.S ⊆ ThetaBulkM n τ τA τ' At l u →
        ∀ z ∈ T.S, ComparisonMomentAt M T ε ℓ z) := by
  filter_upwards [comparison_uniform_ext (C4 := C4) (r := r) (r₀ := r₀) (rJ := rJ) (rK := rK)
      (τA := τA) h0 h01 hc hCm hτ hτ1 h' h1' ℓ hε,
    comparison_uniform_edge (C4 := C4) (r := r) (r₀ := r₀) (rJ := rJ) (rK := rK)
      (τA := τA) h0 h01 hc hCm hτ hτ1 hτ' ℓ hε,
    comparison_uniform_bulk (C4 := C4) (r := r) (r₀ := r₀) (rJ := rJ) (rK := rK)
      (τA := τA) h0 h01 hc hCm hτ hτ1 h' h1' hc₀ ℓ hε]
    with n he hx hb M T HM HT
  exact ⟨he M T HM HT, hx M T HM HT, hb M T HM HT⟩

end AnisotropicLocalLaws
