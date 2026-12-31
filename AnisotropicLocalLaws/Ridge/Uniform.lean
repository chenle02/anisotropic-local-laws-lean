import AnisotropicLocalLaws.Ridge.UniformModels

/-! # Uniform ridge probability bounds

`ridge_uniform_rows` gives one size threshold for all admissible ridge models.
`ridge_regularized_uniform` expresses the inverse and error bounds for the standing assumptions,
positive definite covariance and penalty, and ridge positivity.
-/

open MeasureTheory Filter Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators MatrixOrder

universe u

namespace AnisotropicLocalLaws

/-- For fixed admissible parameters and `0 < τ < 1`, a common size threshold gives
all four ridge probability bounds for every model satisfying RidgeModelAt. -/
theorem ridge_uniform_rows {δ c C4 cχ τ : ℝ} {r : ℝ → ℝ → ℕ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hc : 0 < c) (hc1 : c ≤ 1) (hδc : δ ≤ c)
    (hχ : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ < 1)
    {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RidgeRow.{u} n,
      RidgeModelAt M δ c C4 cχ r τ → RidgeUniformBounds M c τ ε D := by
  by_cases hC : 1 ≤ C4 ∧ cχ ≤ 1 / 2
  · refine eventually_forall_of_selection
      (fun n => ⟨ridgeModelFill n,
        ridgeModelFill_at hδ hδ1 hc hc1 hC.1 hχ hC.2 hτ1 r n⟩) (fun s hs => ?_)
    have H := modelSeq_of_modelAt (s := fun n => (s n).toRow) hδ
      (by linarith : δ < 1) (lt_of_lt_of_le one_pos hC.1) hχ (fun n => (hs n).modelAtSize)
    have hinv : c⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ hδc
    obtain ⟨-, -, ha, ht, hb⟩ := ridge_regularized_of_model
      (Sg := fun n => (s n).Sg) (V := fun n => (s n).V) H
      (fun n => (hs n).sigma_pos) (fun n => (hs n).v_pos) hτ
      (fun n => (hs n).sigma_inv.trans hinv) (fun n => (hs n).positivity)
    have he := ridge_inverse_whp_bound (Sg := fun n => (s n).Sg)
      (V := fun n => (s n).V) H (fun n => (hs n).sigma_pos)
      (fun n => (hs n).v_pos) hτ hc (fun n => (hs n).sigma_inv)
      (fun n => (hs n).positivity)
    filter_upwards [he D hD, ha ε hε D hD, ht ε hε D hD, hb ε hε D hD]
      with n he' ha' ht' hb'
    exact ⟨he', fun x y => ha' ((), x, y), fun W hW => ht' ⟨W, hW⟩, hb' ()⟩
  · filter_upwards [eventually_ge_atTop 2] with n hn M HM
    exact False.elim (hC ⟨HM.modelAtSize.one_le_C4_of_size hδ (by omega),
      HM.modelAtSize.c_le_of_size hn⟩)

/-- For `0 < τ < 1`, a common threshold gives the inverse norm and three ridge error bounds
for all models satisfying the standing assumptions, covariance bounds and ridge positivity. -/
theorem ridge_regularized_uniform {τ₀ C4 cχ τ : ℝ} {r : ℝ → ℝ → ℕ}
    (h0 : 0 < τ₀) (h01 : τ₀ < 1) (hc : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ < 1)
    {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ M : RowModel.{u} n,
      ModelAt M τ₀ C4 cχ r → ∀ Sg V : Matrix (Fin M.p) (Fin M.p) ℝ,
      M.B = ridgeB (CFC.sqrt Sg) V → Sg.PosDef → V.PosDef →
      ‖cx Sg‖ ≤ τ₀⁻¹ → ‖cx Sg⁻¹‖ ≤ τ₀⁻¹ →
      2 * τ ≤ lamMin V * ‖cx Sg‖⁻¹ - ‖cx M.A⁻‖ * (1 + √((M.p : ℝ) / n)) ^ 2 →
      RidgeUniformBounds (RidgeRow.mk (n := n) M.Ω M.μ M.p Sg V M.A M.Z M.χ) τ₀ τ ε D := by
  let δ := min τ₀ (1 / 2)
  have hd : 0 < δ := lt_min h0 (by norm_num)
  have hdc : δ ≤ τ₀ := min_le_left _ _
  have hinv : τ₀⁻¹ ≤ δ⁻¹ := inv_anti₀ hd hdc
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (ridge_uniform_rows.{u} (C4 := C4) (r := r) hd (min_le_right _ _)
      h0 h01.le hdc hc hτ hτ1 hε hD)
  refine ⟨N, fun n hn M HM Sg V hB hS hV _hSn hSi hpos => ?_⟩
  let R := RidgeRow.mk (n := n) M.Ω M.μ M.p Sg V M.A M.Z M.χ
  have hrow : R.toRow = M := by
    change RowModel.mk (n := n) M.Ω M.μ M.p (ridgeB (CFC.sqrt Sg) V) M.A M.Z M.χ = M
    rw [← hB]
  refine hN n hn R ⟨?_, hS, hV, hSi, fun _ => hpos⟩
  rw [hrow]
  refine { HM with
    norm_A_low := fun hn => hdc.trans (HM.norm_A_low hn)
    norm_A := HM.norm_A.trans hinv
    norm_B := HM.norm_B.trans hinv
    aspect_low := ?_
    aspect := ?_ }
  · exact (mul_le_mul_of_nonneg_right hdc (Nat.cast_nonneg n)).trans HM.aspect_low
  · exact HM.aspect.trans (mul_le_mul_of_nonneg_right hinv (Nat.cast_nonneg n))

end AnisotropicLocalLaws
