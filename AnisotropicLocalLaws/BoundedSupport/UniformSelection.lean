import AnisotropicLocalLaws.BoundedSupport.UniformCore

/-! # Selection of uniform thresholds for bounded support models

`trunc_radModel` verifies the finite-size bounded support assumptions for independent signs.
`trunc_select` turns a threshold valid for every admissible sequence into a threshold
valid uniformly over finite-size models and additional domain data.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u v

namespace AnisotropicLocalLaws

/-- Independent scaled signs satisfy the finite-size bounded support assumptions
when the moment and exponent constants satisfy the stated bounds. -/
theorem trunc_radModel {τ₀ C4 cχ : ℝ} (h0 : 0 < τ₀) (h01 : τ₀ ≤ 1) (hC : 1 ≤ C4)
    (hc : 0 < cχ) (hc2 : cχ ≤ 1 / 2) (n : ℕ) : TruncAt (radModel.{u} n) τ₀ C4 cχ := by
  have H := radModel_modelAt.{u} h0 h01 hC hc hc2 (fun _ _ => 0) n
  refine ⟨H.symm_B, H.symm_A, H.norm_A_low, H.norm_A, H.norm_B, H.aspect_low, H.aspect,
    zero_le_one.trans hC, fun a b => ⟨H.meas a b, H.int4 a b, H.mean a b, H.var a b,
      H.fourth a b⟩, H.indep, ?_, H.chi_low, H.chi_high, Or.inl H.ident⟩
  exact Eventually.of_forall fun ω a b => (abs_sgn _ _).trans_le
    (abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)).le

/-- A conclusion holding eventually along every admissible sequence holds eventually
uniformly over all finite-size models and the specified additional data. -/
theorem trunc_select {τ₀ C4 cχ : ℝ} (h0 : 0 < τ₀) (h01 : τ₀ ≤ 1) (hc : 0 < cχ)
    {X : Type v} (x₀ : X) {G P : ∀ n, RowModel.{u} n → X → Prop}
    (fill : ∀ n, G n (radModel n) x₀)
    (h : ∀ (s : ∀ n, RowModel.{u} n) (x : ℕ → X), (∀ n, TruncAt (s n) τ₀ C4 cχ) →
      (∀ n, G n (s n) (x n)) → ∀ᶠ n : ℕ in atTop, P n (s n) (x n)) :
    ∀ᶠ n : ℕ in atTop, ∀ (M : RowModel.{u} n) (x : X), TruncAt M τ₀ C4 cχ →
      G n M x → P n M x := by
  by_cases hC : 1 ≤ C4 ∧ cχ ≤ 1 / 2
  · have key := eventually_forall_of_selection (C := fun n => RowModel.{u} n × X)
      (Adm := fun n c => TruncAt c.1 τ₀ C4 cχ ∧ G n c.1 c.2) (P := fun n c => P n c.1 c.2)
      (fun n => ⟨(radModel n, x₀), trunc_radModel h0 h01 hC.1 hc hC.2 n, fill n⟩)
      (fun s hs => h (fun n => (s n).1) (fun n => (s n).2) (fun n => (hs n).1)
        fun n => (hs n).2)
    filter_upwards [key] with n hn M x hM hG
    exact hn (M, x) ⟨hM, hG⟩
  · filter_upwards [eventually_ge_atTop 2] with n hn M x hM _
    exact absurd ⟨hM.one_le_C4 h0 (by omega), hM.c_le hn⟩ hC

end AnisotropicLocalLaws
