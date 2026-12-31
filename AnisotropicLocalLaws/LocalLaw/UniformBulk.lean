import AnisotropicLocalLaws.LocalLaw.UniformCore

/-! # Local laws uniform over models and bulk components

`bulk_uniform` gives a common probability threshold for anisotropic and averaged
bounds over all models with fixed standing constants and all regular bulk components
with a common positive interior bound. The spectral point and excluded atom set
may also vary after this threshold is chosen.
-/

open MeasureTheory Filter Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

/-- With fixed standing constants and a positive lower interior bound, the bulk
anisotropic and averaged laws have one probability threshold over all models,
regular components, excluded atom sets, and spectral points. -/
theorem bulk_uniform {τ₀ C4 cχ τ τA τ' c₀ : ℝ} {r : ℝ → ℝ → ℕ} (h0 : 0 < τ₀) (h01 : τ₀ < 1)
    (hc : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ < 1) (h' : 0 < τ') (h1' : τ' < 1) (hc₀ : 0 < c₀)
    {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, ModelAt M τ₀ C4 cχ r → ∀ (l u : ℝ) (c : ℝ → ℝ),
      RegBulk M.B M.A l u τ c → c₀ ≤ c (τ' / 2) → ∀ At : Set ℝ,
        ∀ z ∈ ThetaBulkM n τ τA τ' At l u, BothLaws M ε D z := by
  have key := model_select_data (C4 := C4) (r := r) h0 h01.le hc (X := (ℝ × ℝ) × Set ℝ)
    ((0, 0), ∅)
    (G := fun n M w => (ThetaBulkM n τ τA τ' w.2 w.1.1 w.1.2).Nonempty →
      ∃ c : ℝ → ℝ, RegBulk M.B M.A w.1.1 w.1.2 τ c ∧ c₀ ≤ c (τ' / 2))
    (P := fun n M w => ∀ z ∈ ThetaBulkM n τ τA τ' w.2 w.1.1 w.1.2, BothLaws M ε D z)
    (fun n => by
      rintro ⟨w, hw⟩
      have h1 : (0 : ℝ) + τ' ≤ w.re := hw.2.1
      have h2 : w.re ≤ 0 - τ' := hw.2.2
      linarith)
    fun s x Hs hG => by
      have hC4 : 0 < C4 := lt_of_lt_of_le one_pos ((Hs 1).one_le_C4_of_size h0 le_rfl)
      have H := modelSeq_of_modelAt h0 h01 hC4 hc Hs
      have hR : ∀ n, 1 ≤ n →
          (ThetaBulkN τ τA τ' (fun n => (x n).2) (fun n => (x n).1.1) (fun n => (x n).1.2)
            n).Nonempty →
          ∃ c : ℝ → ℝ, RegBulk (s n).B (s n).A (x n).1.1 (x n).1.2 τ c ∧ c₀ ≤ c (τ' / 2) :=
        fun n _ hne => hG n hne
      have a1 := (main_bulk_law H hτ hτ1 h' h1' le_rfl hc₀ hR).2
      have a2 := main_bulk_average H hτ hτ1 h' h1' le_rfl hc₀ hR
        (greenComparison_bulk H hτ hτ1 h' h1' le_rfl hc₀ hR)
      filter_upwards [bothLaws_of_seq (s := s) a1 a2 hε hD, eventually_ge_atTop 1] with n hn hn1
      exact hn hn1
  filter_upwards [key] with n hn M HM l u c hreg hc0 At z hz
  exact hn M ((l, u), At) HM (fun _ => ⟨c, hreg, hc0⟩) z hz

end AnisotropicLocalLaws
