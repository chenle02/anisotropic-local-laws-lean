import AnisotropicLocalLaws.LocalLaw.EntrywiseCore

/-! # Uniform entrywise local laws

`entrywise_full_spectrum_uniform` bounds entries and their maxima on the full domain.
`entrywise_edge_uniform_exists` chooses a common regular-edge radius.
`entrywise_bulk_uniform` treats regular bulk components with a common interior bound.
The exterior and support-separated bounds also hold in deterministic real orthonormal bases.
-/

open MeasureTheory Filter
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

/-- With regular edges and bulk components, the entrywise local law holds on the
full spectral domain with one threshold for all models with fixed standing constants.
The bound controls entries and their maxima in every deterministic real orthonormal basis. -/
theorem entrywise_full_spectrum_uniform {τ₀ C4 cχ τ τA : ℝ} {r : ℝ → ℝ → ℕ} {c : ℝ → ℝ}
    (h0 : 0 < τ₀) (h01 : τ₀ < 1) (hc : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ < 1)
    (hτA : 0 < τA) {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, ModelAt M τ₀ C4 cχ r →
      (∀ e : Bool × Fin (detN M.B M.A), ∃ he,
        IsRegularEdge M.B M.A τ (endPt (detL M.B M.A) (detR M.B M.A) e) he) →
      (∀ k, RegBulk M.B M.A (detL M.B M.A k) (detR M.B M.A k) τ c) →
      ∀ z ∈ ThetaAllM M τ τA, EntrywiseBound M ε D z (M.χ + PsiM M z) := by
  filter_upwards [full_spectrum_uniform (C4 := C4) (r := r) (c := c) h0 h01 hc hτ hτ1 hτA
    hε (show 0 < D + 4 by linarith), eventually_ge_atTop (Nat.ceil (τ₀⁻¹ + 2)),
    eventually_one_le_natCast] with n hn hnC hn1 M HM hR hb z hz
  exact entrywise_bound_of_aniso hn1 (entrywise_card_pairs HM hnC hn1)
    (add_nonneg ((Real.rpow_nonneg (Nat.cast_nonneg n) _).trans HM.chi_low) (by
      unfold PsiM
      have : 0 < z.im := hz.1
      positivity)) (hn M HM hR hb z hz).1

/-- A radius depending only on τ₀ and τ gives entrywise local laws near regular edges,
with a common threshold over models, edges, points, and deterministic real orthonormal bases. -/
theorem entrywise_edge_uniform_exists {τ₀ τ : ℝ} (h0 : 0 < τ₀) (h01 : τ₀ < 1)
    (hτ : 0 < τ) (hτ1 : τ < 1) :
    ∃ τ' : ℝ, 0 < τ' ∧ ∀ {C4 cχ τA : ℝ} {r : ℝ → ℝ → ℕ}, 0 < cχ →
      ∀ {ε D : ℝ}, 0 < ε → 0 < D → ∀ᶠ n : ℕ in atTop,
        ∀ M : RowModel.{u} n, ModelAt M τ₀ C4 cχ r → ∀ x : ℝ,
          (∃ he, IsRegularEdge M.B M.A τ x he) → ∀ At : Set ℝ,
            ∀ z ∈ ThetaEdgeM n τ τA τ' At x,
              EntrywiseBound M ε D z (M.χ + PsiM M z) := by
  obtain ⟨τ', hpos, h⟩ := edge_uniform_exists.{u} h0 h01 hτ hτ1
  refine ⟨τ', hpos, ?_⟩
  intro C4 cχ τA r hc ε D hε hD
  filter_upwards [uLaws_iff.mp (h (C4 := C4) (r := r) (τA := τA) hc)
    ε hε (D + 4) (by linarith), eventually_ge_atTop (Nat.ceil (τ₀⁻¹ + 2)),
    eventually_one_le_natCast] with n hn hnC hn1 M HM x hx At z hz
  exact entrywise_bound_of_aniso hn1 (entrywise_card_pairs HM hnC hn1)
    (add_nonneg ((Real.rpow_nonneg (Nat.cast_nonneg n) _).trans HM.chi_low) (by
      unfold PsiM
      have : 0 < z.im := hz.1.1
      positivity)) (hn M HM (x, At) hx z hz).1

/-- The entrywise local law holds on regular bulk domains with one threshold over
models and components having a common positive interior bound. -/
theorem entrywise_bulk_uniform {τ₀ C4 cχ τ τA τ' c₀ : ℝ} {r : ℝ → ℝ → ℕ}
    (h0 : 0 < τ₀) (h01 : τ₀ < 1) (hc : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ < 1)
    (h' : 0 < τ') (h1' : τ' < 1) (hc₀ : 0 < c₀) {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, ModelAt M τ₀ C4 cχ r →
      ∀ (l u : ℝ) (c : ℝ → ℝ), RegBulk M.B M.A l u τ c → c₀ ≤ c (τ' / 2) →
        ∀ At : Set ℝ, ∀ z ∈ ThetaBulkM n τ τA τ' At l u,
          EntrywiseBound M ε D z (M.χ + PsiM M z) := by
  filter_upwards [bulk_uniform (C4 := C4) (r := r) (τA := τA) h0 h01 hc hτ hτ1 h' h1' hc₀
    hε (show 0 < D + 4 by linarith), eventually_ge_atTop (Nat.ceil (τ₀⁻¹ + 2)),
    eventually_one_le_natCast] with n hn hnC hn1 M HM l u c hR hc0 At z hz
  exact entrywise_bound_of_aniso hn1 (entrywise_card_pairs HM hnC hn1)
    (add_nonneg ((Real.rpow_nonneg (Nat.cast_nonneg n) _).trans HM.chi_low) (by
      unfold PsiM
      have : 0 < z.im := hz.1.1
      positivity)) (hn M HM l u c hR hc0 At z hz).1

/-- Under the standing assumptions, the entrywise local law holds on the exterior
domain with one threshold over models, points, and deterministic real orthonormal bases. -/
theorem entrywise_exterior_uniform {τ₀ C4 cχ τ τA τ' : ℝ} {r : ℝ → ℝ → ℕ}
    (h0 : 0 < τ₀) (h01 : τ₀ < 1) (hc : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ < 1)
    (h' : 0 < τ') (h1' : τ' < 1) {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, ModelAt M τ₀ C4 cχ r → ∀ At : Set ℝ,
      ∀ z ∈ ThetaExtM M τ τA τ' At, EntrywiseBound M ε D z (M.χ + PsiM M z) := by
  filter_upwards [exterior_uniform (C4 := C4) (r := r) (τA := τA) h0 h01 hc hτ hτ1 h' h1'
    hε (show 0 < D + 4 by linarith), eventually_ge_atTop (Nat.ceil (τ₀⁻¹ + 2)),
    eventually_one_le_natCast] with n hn hnC hn1 M HM At z hz
  exact entrywise_bound_of_aniso hn1 (entrywise_card_pairs HM hnC hn1)
    (add_nonneg ((Real.rpow_nonneg (Nat.cast_nonneg n) _).trans HM.chi_low) (by
      unfold PsiM
      have : 0 < z.im := hz.1.1
      positivity)) (hn M HM At z hz).1

/-- If every edge is regular, the entrywise local law holds on the domain separated
from the support, uniformly over models, with scale `χ + √(Im m/(nη))`. -/
theorem entrywise_outside_spectrum_uniform {τ₀ C4 cχ τ τA : ℝ} {r : ℝ → ℝ → ℕ}
    (h0 : 0 < τ₀) (hc : 0 < cχ) (hτ : 0 < τ) (hτA : 0 < τA)
    {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, ModelAt M τ₀ C4 cχ r →
      (∀ e : Bool × Fin (detN M.B M.A), ∃ he,
        IsRegularEdge M.B M.A τ (endPt (detL M.B M.A) (detR M.B M.A) e) he) →
      ∀ z ∈ ThetaRigM M τ τA,
        EntrywiseBound M ε D z (M.χ + √((mdet M.B M.A z).im / (n * z.im))) := by
  filter_upwards [outside_spectrum_uniform (C4 := C4) (r := r) (τA := τA) h0 hc hτ hτA
    hε (show 0 < D + 4 by linarith), eventually_ge_atTop (Nat.ceil (τ₀⁻¹ + 2)),
    eventually_one_le_natCast] with n hn hnC hn1 M HM hR z hz
  exact entrywise_bound_of_aniso hn1 (entrywise_card_pairs HM hnC hn1)
    (add_nonneg ((Real.rpow_nonneg (Nat.cast_nonneg n) _).trans HM.chi_low)
      (Real.sqrt_nonneg _)) (hn M HM hR z hz)

end AnisotropicLocalLaws
