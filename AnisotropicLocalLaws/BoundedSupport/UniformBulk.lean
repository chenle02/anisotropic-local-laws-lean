import AnisotropicLocalLaws.BoundedSupport.UniformCorollaries

/-! # Uniform finite-size local laws in regular bulk intervals

`trunc_bddLaw_bulk_uniform` gives the three local-law probability bounds in regular bulk.
Its size threshold is common to all admissible models and intervals with the fixed
positive regularity lower bound.
-/

open MeasureTheory Filter Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

/-- The anisotropic and two averaged local-law bounds hold in regular bulk beyond
a size threshold common to all models and intervals with the fixed regularity lower bound. -/
theorem trunc_bddLaw_bulk_uniform {τ₀ C4 cχ τ τA τ' c₀ : ℝ} (h0 : 0 < τ₀)
    (h01 : τ₀ < 1) (hc : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ < 1) (h' : 0 < τ')
    (h1' : τ' < 1) (hc₀ : 0 < c₀) {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, TruncAt M τ₀ C4 cχ →
      ∀ (l r : ℝ) (c : ℝ → ℝ), RegBulk M.B M.A l r τ c → c₀ ≤ c (τ' / 2) →
        ∀ At : Set ℝ, ∀ z ∈ ThetaBulkM n τ τA τ' At l r, BddLawsAt M ε D z 1 := by
  have key := trunc_select (C4 := C4) h0 h01.le hc (X := (ℝ × ℝ) × Set ℝ) ((0, 0), ∅)
    (G := fun n M w => (ThetaBulkM n τ τA τ' w.2 w.1.1 w.1.2).Nonempty →
      ∃ c : ℝ → ℝ, RegBulk M.B M.A w.1.1 w.1.2 τ c ∧ c₀ ≤ c (τ' / 2))
    (P := fun n M w => ∀ z ∈ ThetaBulkM n τ τA τ' w.2 w.1.1 w.1.2, BddLawsAt M ε D z 1)
    (fun _ => by
      rintro ⟨z, hz⟩
      have h1 : (0 : ℝ) + τ' ≤ z.re := hz.2.1
      have h2 : z.re ≤ 0 - τ' := hz.2.2
      linarith)
    fun s x hs hG => by
      have H := (TruncAt.detSeq h0 h01 hs).modelSeq
      have T := TruncAt.truncAS hc hs
      have hh := H.bulk_imh_ge hτ h' h1' le_rfl (fun n => (x n).2)
        (fun n => (x n).1.1) (fun n => (x n).1.2) (fun n _ => hG n)
      have V := vertDom_bulk τ τA τ' (fun n => (x n).2)
        (fun n => (x n).1.1) (fun n => (x n).1.2)
      obtain ⟨hω, hω1⟩ := bulkOm_mem hc₀ h' h1'
      have L := H.bddLawAS_imh V hτ hτ1 le_rfl hω hω1 hh
        (fun n => (s n).Ω) (fun n => (s n).μ) (fun n => (s n).Z)
        (fun n => (s n).χ) C4 cχ T.entriesAS T.up_ev
      filter_upwards [trunc_domLaw_at L hε hD, eventually_ge_atTop 1] with n hn hn1
      exact hn hn1
  filter_upwards [key] with n hn M hM l r c hR hcl At
  exact hn M ((l, r), At) hM (fun _ => ⟨c, hR, hcl⟩)

end AnisotropicLocalLaws
