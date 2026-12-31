import AnisotropicLocalLaws.BoundedSupport.UniformBulk

/-! # Uniform local laws on the common spectral domain

`TruncAt.regularModel` combines bounded deterministic data with regular support endpoints.
`TruncAt.detN_pos` proves existence of a support interval at positive sizes.
`truncated_common_uniform` gives local-law probability bounds on the common domain.
-/

open MeasureTheory Filter Set Metric
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

/-- Symmetry, norm and aspect ratio bounds, and regularity of the actual support
endpoints supply a regular deterministic model. -/
theorem TruncAt.regularModel {n : ℕ} {M : RowModel.{u} n} {τ₀ C4 cχ τ : ℝ}
    (H : TruncAt M τ₀ C4 cχ) (h0 : 0 < τ₀) (h01 : τ₀ ≤ 1) (hτ : 0 < τ)
    (hτ1 : τ ≤ 1) (hn : 1 ≤ n)
    (hR : ∀ e : Bool × Fin (detN M.B M.A), ∃ he,
      IsRegularEdge M.B M.A τ (endPt (detL M.B M.A) (detR M.B M.A) e) he) :
    RegularModel M.B M.A τ₀ τ (detAtoms M.B M.A) (detL M.B M.A) (detR M.B M.A) := by
  have hy := H.aspect_ratio hn
  simp only [Fintype.card_fin] at hy
  exact regularModel_detLaw H.symm_B H.symm_A h0 h01 hτ hτ1 H.norm_A H.norm_B hy.1 hy.2 hR

/-- The positive population norm and aspect ratio bounds give a support interval
at every positive size. -/
theorem TruncAt.detN_pos {n : ℕ} {M : RowModel.{u} n} {τ₀ C4 cχ : ℝ}
    (H : TruncAt M τ₀ C4 cχ) (h0 : 0 < τ₀) (hn : 1 ≤ n) : 0 < detN M.B M.A := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hp0 : (0 : ℝ) < M.p := (mul_pos h0 hn0).trans_le H.aspect_low
  have hp : 0 < M.p := by exact_mod_cast hp0
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Fin M.p) := ⟨⟨0, hp⟩⟩
  have hA : M.A ≠ 0 := by
    intro he
    have hcx : cx M.A = 0 := by rw [he]; exact Matrix.map_zero _ Complex.ofReal_zero
    have h := H.norm_A_low hn
    rw [hcx, norm_zero] at h
    linarith
  exact _root_.AnisotropicLocalLaws.detN_pos H.symm_B H.symm_A hA

/-- Regularity of all actual support endpoints and bulk intervals gives anisotropic
and averaged local laws on the common spectral domain, uniformly over admissible models. -/
theorem truncated_common_uniform {τ₀ C4 cχ τ τA : ℝ} {c : ℝ → ℝ}
    (h0 : 0 < τ₀) (h01 : τ₀ < 1) (hc : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ < 1)
    (hτA : 0 < τA) {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, TruncAt M τ₀ C4 cχ →
      (∀ e : Bool × Fin (detN M.B M.A), ∃ he,
        IsRegularEdge M.B M.A τ (endPt (detL M.B M.A) (detR M.B M.A) e) he) →
      (∀ k, RegBulk M.B M.A (detL M.B M.A k) (detR M.B M.A k) τ c) →
      ∀ z ∈ ThetaAllM M τ τA, TruncLawsAt M ε D z := by
  have h' : 0 < tauP τ₀ τ τA := tauP_pos h0 hτ hτA
  have hT : tauP τ₀ τ τA ≤ edgeTau τ₀ τ := min_le_right _ _
  have h1' : tauP τ₀ τ τA < 1 := (hT.trans (edgeTau_le h0 hτ hτ1.le)).trans_lt hτ1
  by_cases hc0 : 0 < c (tauP τ₀ τ τA / 2)
  · filter_upwards [truncated_exterior_uniform (C4 := C4) (τA := τA)
      h0 h01 hc hτ hτ1 h' h1' hε hD,
      truncated_edge_uniform (C4 := C4) (τA := τA)
        h0 h01 hc hτ hτ1 hT hε hD,
      truncated_bulk_uniform (C4 := C4) (τA := τA)
        h0 h01 hc hτ hτ1 h' h1' hc0 hε hD,
      eventually_ge_atTop 1] with n hout hedge hbulk hn M hM hR hb z hz
    have H := hM.regularModel h0 h01.le hτ hτ1.le hn hR
    rcases H.cover (min_le_left _ _) (fun γ hγ => hz.2.2.2.2 γ (Finset.mem_coe.mpr hγ)) with
      hE | ⟨e, he⟩ | ⟨k, hk⟩
    · exact (hout M hM (detAtoms M.B M.A : Set ℝ) z ⟨hz, hE⟩).1
    · obtain ⟨he', hreg⟩ := hR e
      exact (hedge M hM (endPt (detL M.B M.A) (detR M.B M.A) e) he' hreg
        (mem_range_self e) (detAtoms M.B M.A : Set ℝ) z ⟨hz, he⟩).1
    · exact (hbulk M hM (detL M.B M.A k) (detR M.B M.A k) c (hb k) le_rfl
        (detAtoms M.B M.A : Set ℝ) z ⟨hz, hk⟩).1
  · filter_upwards [eventually_ge_atTop 1] with n hn M hM _ hb _ _
    have k : Fin (detN M.B M.A) := ⟨0, hM.detN_pos h0 hn⟩
    exact (hc0 ((hb k).pos _ (by positivity))).elim

end AnisotropicLocalLaws
