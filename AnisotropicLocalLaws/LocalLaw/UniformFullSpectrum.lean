import AnisotropicLocalLaws.LocalLaw.EventualRegularity
import AnisotropicLocalLaws.LocalLaw.UniformBulk
import AnisotropicLocalLaws.LocalLaw.UniformEdge
import AnisotropicLocalLaws.LocalLaw.UniformExterior

/-! # Full-domain local laws uniform over models

`full_spectrum_uniform_const` gives a common probability threshold over models
whose edges and bulk components are regular with a common positive interior bound.
`full_spectrum_uniform` gives the same two local laws when all bulk components
share one regularity function.
-/

open MeasureTheory Filter Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

/-- Both full-domain local laws have one probability threshold over models with
fixed standing constants, regular edges, and regular bulk components whose interior
regularity constants have a common positive lower bound. -/
theorem full_spectrum_uniform_const {τ₀ C4 cχ τ τA c₀ : ℝ} {r : ℝ → ℝ → ℕ} (h0 : 0 < τ₀)
    (h01 : τ₀ < 1) (hc : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ < 1) (hτA : 0 < τA) (hc₀ : 0 < c₀)
    {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, ModelAt M τ₀ C4 cχ r →
      (∀ e : Bool × Fin (detN M.B M.A), ∃ he,
        IsRegularEdge M.B M.A τ (endPt (detL M.B M.A) (detR M.B M.A) e) he) →
      (∀ k, ∃ c : ℝ → ℝ, RegBulk M.B M.A (detL M.B M.A k) (detR M.B M.A k) τ c ∧
        c₀ ≤ c (tauP τ₀ τ τA / 2)) →
      ∀ z ∈ ThetaAllM M τ τA, BothLaws M ε D z := by
  have h' : 0 < tauP τ₀ τ τA := tauP_pos h0 hτ hτA
  have hT : tauP τ₀ τ τA ≤ edgeTau τ₀ τ := min_le_right _ _
  have h1' : tauP τ₀ τ τA < 1 := (hT.trans (edgeTau_le h0 hτ hτ1.le)).trans_lt hτ1
  filter_upwards [exterior_uniform (C4 := C4) (r := r) (τA := τA) h0 h01 hc hτ hτ1 h' h1' hε hD,
    edge_uniform (C4 := C4) (r := r) (τA := τA) h0 h01 hc hτ hτ1 hT hε hD,
    bulk_uniform (C4 := C4) (r := r) (τA := τA) h0 h01 hc hτ hτ1 h' h1' hc₀ hε hD,
    eventually_ge_atTop 1] with n a1 a2 a3 hn1 M HM hR hb z hz
  have RM := HM.regularModel_det h0 h01.le hτ hτ1.le hn1 hR
  rcases RM.cover (min_le_left _ _) (fun γ hγ => hz.2.2.2.2 γ (Finset.mem_coe.mpr hγ)) with
    hE | ⟨e, he⟩ | ⟨k, hk⟩
  · exact a1 M HM _ z ⟨hz, hE⟩
  · exact a2 M HM _ (hR e) _ z ⟨hz, he⟩
  · obtain ⟨c, hc1, hc2⟩ := hb k
    exact a3 M HM _ _ c hc1 hc2 _ z ⟨hz, hk⟩

/-- Both full-domain local laws have one probability threshold over models with
fixed standing constants, regular edges, and a common bulk regularity function. -/
theorem full_spectrum_uniform {τ₀ C4 cχ τ τA : ℝ} {r : ℝ → ℝ → ℕ} {c : ℝ → ℝ} (h0 : 0 < τ₀)
    (h01 : τ₀ < 1) (hc : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ < 1) (hτA : 0 < τA) {ε D : ℝ}
    (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, ModelAt M τ₀ C4 cχ r →
      (∀ e : Bool × Fin (detN M.B M.A), ∃ he,
        IsRegularEdge M.B M.A τ (endPt (detL M.B M.A) (detR M.B M.A) e) he) →
      (∀ k, RegBulk M.B M.A (detL M.B M.A k) (detR M.B M.A k) τ c) →
      ∀ z ∈ ThetaAllM M τ τA, BothLaws M ε D z := by
  have h' : 0 < tauP τ₀ τ τA := tauP_pos h0 hτ hτA
  by_cases hpos : 0 < c (tauP τ₀ τ τA / 2)
  · filter_upwards [full_spectrum_uniform_const (C4 := C4) (r := r) h0 h01 hc hτ hτ1 hτA hpos
      hε hD] with n hn M HM hR hb
    exact hn M HM hR fun k => ⟨c, hb k, le_rfl⟩
  · filter_upwards [full_spectrum_uniform_const (C4 := C4) (r := r) (c₀ := 1) h0 h01 hc hτ hτ1
      hτA one_pos hε hD] with n hn M HM hR hb
    exact hn M HM hR fun k => absurd ((hb k).pos _ (half_pos h')) hpos

end AnisotropicLocalLaws
