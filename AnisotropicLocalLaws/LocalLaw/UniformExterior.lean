import AnisotropicLocalLaws.LocalLaw.UniformCore

/-! # Exterior local laws uniform over models

`exterior_uniform` gives a common probability threshold for the anisotropic and
averaged local laws on exterior domains. It is uniform over models satisfying
the standing assumptions with fixed constants, excluded atom sets, and spectral points.
-/

open MeasureTheory Filter Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

/-- With fixed standing constants and exterior parameters, both local laws have
one probability threshold over models, excluded atom sets, and exterior domain points. -/
theorem exterior_uniform {τ₀ C4 cχ τ τA τ' : ℝ} {r : ℝ → ℝ → ℕ} (h0 : 0 < τ₀) (h01 : τ₀ < 1)
    (hc : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ < 1) (h' : 0 < τ') (h1' : τ' < 1) {ε D : ℝ} (hε : 0 < ε)
    (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, ModelAt M τ₀ C4 cχ r → ∀ At : Set ℝ,
      ∀ z ∈ ThetaExtM M τ τA τ' At, BothLaws M ε D z := by
  have key := model_select_data (C4 := C4) (r := r) h0 h01.le hc (X := Set ℝ) ∅
    (G := fun _ _ _ => True)
    (P := fun n M At => ∀ z ∈ ThetaExtM M τ τA τ' At, BothLaws M ε D z) (fun _ => trivial)
    fun s x Hs _ => by
      have hC4 : 0 < C4 := lt_of_lt_of_le one_pos ((Hs 1).one_le_C4_of_size h0 le_rfl)
      have H := modelSeq_of_modelAt h0 h01 hC4 hc Hs
      obtain ⟨a1, a2⟩ := exterior_local_laws (τA := τA) (Atoms := x) H hτ hτ1 h' h1'
      filter_upwards [bothLaws_of_seq (s := s) a1 a2 hε hD, eventually_ge_atTop 1] with n hn hn1
      exact hn hn1
  filter_upwards [key] with n hn M HM At
  exact hn M At HM trivial

end AnisotropicLocalLaws
