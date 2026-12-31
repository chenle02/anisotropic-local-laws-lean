import AnisotropicLocalLaws.Stability.Remarks

/-! # Selecting a root from a quadratic error bound

`edgeStep_root_from_move` preserves root selection under small coordinate changes.
`edgeStep_bound_of_branch` gives a stability bound in terms of the residual and separation.
`edgeStep_quadratic_wrong_root` shows that the quadratic bound alone permits the other root.
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace AnisotropicLocalLaws

/-- Small movements of two coordinates preserve the selected root under a strong
quadratic separation bound, with an error bounded by `Γ * δ / ‖Q‖`. -/
theorem edgeStep_root_from_move {P Q P₁ Q₁ : ℂ} {Γ δ ε : ℝ}
    (hq : 0 < ‖Q‖) (hquad : ‖P - Q‖ * ‖P + Q‖ ≤ Γ * δ)
    (hstrong : 4 * (Γ * δ) ≤ ‖Q‖ ^ 2)
    (hprev : ‖P₁ - Q₁‖ < ‖Q₁‖ / 4)
    (hP : ‖P - P₁‖ ≤ ε) (hQ : ‖Q - Q₁‖ ≤ ε) (hmove : 4 * ε ≤ ‖Q‖) :
    ‖P - Q‖ < ‖Q‖ / 4 ∧ ‖P - Q‖ ≤ Γ * δ / ‖Q‖ := by
  have he : P - Q = (P - P₁) + (P₁ - Q₁) - (Q - Q₁) := by ring
  have hd : ‖P - Q‖ ≤ ‖P₁ - Q₁‖ + 2 * ε := by
    rw [he]
    have h1 := norm_sub_le ((P - P₁) + (P₁ - Q₁)) (Q - Q₁)
    have h2 := norm_add_le (P - P₁) (P₁ - Q₁)
    linarith
  have hq₁ : ‖Q₁‖ ≤ ‖Q‖ + ε := by
    have h := norm_sub_norm_le Q₁ Q
    rw [norm_sub_rev Q₁ Q] at h
    linarith
  exact edge_b (norm_nonneg _) hq (edge_quadratic_real hquad).1 hstrong (by linarith)

/-- A quadratic error bound and root selection in the strong separation regime give
an error of order `δ / (g + √δ)`, with the displayed explicit constant. -/
theorem edgeStep_bound_of_branch {P Q : ℂ} {Λ δ g Γ c8 cg B : ℝ}
    (hδ : 0 < δ) (hg : 0 ≤ g) (hΓ : 1 / 4 ≤ Γ) (hc8 : 0 ≤ c8)
    (hcg : 0 ≤ cg) (hB0 : 0 ≤ B) (hq : 0 < ‖Q‖)
    (hgq : g ≤ cg * ‖Q‖) (hB : g + √δ ≤ B)
    (hquad : ‖P - Q‖ * ‖P + Q‖ ≤ Γ * δ)
    (hchi : Λ ≤ c8 * ‖P - Q‖ + δ)
    (hroot : 4 * (Γ * δ) ≤ ‖Q‖ ^ 2 → ‖P - Q‖ < 7 * ‖Q‖ / 4) :
    Λ ≤ (c8 * Γ * (cg + 1) +
      c8 * (2 + √5) * √Γ * (2 * cg * √Γ + 1) + 2 * B) * δ / (g + √δ) := by
  have hΓ0 : 0 ≤ Γ := by linarith
  have hA : 0 ≤ c8 * Γ * (cg + 1) := by positivity
  have hW : 0 ≤ c8 * (2 + √5) * √Γ * (2 * cg * √Γ + 1) := by positivity
  by_cases hstrong : 4 * (Γ * δ) ≤ ‖Q‖ ^ 2
  · have hpoint := edge_point_G hc8 (mul_nonneg hΓ0 hδ.le) hq hquad hchi hstrong (hroot hstrong)
    have h := edge_conclusion_G hδ hg hΓ hc8 hgq hB hq hstrong hpoint.2.1
    exact h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith : c8 * Γ * (cg + 1) + B ≤ _) hδ.le) (by positivity))
  · have hweak := lt_of_not_ge hstrong
    have hpoint := edge_point_G' hc8 hquad hchi hweak
    have h := edge_conclusion_G' hδ hg hΓ0 hc8 hcg hgq hB (norm_nonneg Q) hweak hpoint
    exact h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith : c8 * (2 + √5) * √Γ * (2 * cg * √Γ + 1) + B ≤ _) hδ.le) (by positivity))

/-- For `Q = q > 0` the choice `P = -Q` satisfies the bound `|P - Q| |P + Q| ≤ δ` for every `δ ≥ 0`
but violates `|P - Q| < 7 |Q| / 4`. -/
theorem edgeStep_quadratic_wrong_root {q δ : ℝ} (hq : 0 < q) (hδ : 0 ≤ δ) :
    let Q : ℂ := q
    let P : ℂ := -Q
    ‖P - Q‖ * ‖P + Q‖ ≤ δ ∧
      ¬ ‖P - Q‖ < 7 * ‖Q‖ / 4 := by
  dsimp
  have hnorm : ‖-(q : ℂ) - (q : ℂ)‖ = 2 * q := by
    rw [show -(q : ℂ) - (q : ℂ) = -((2 * q : ℝ) : ℂ) by push_cast; ring,
      norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  simp only [neg_add_cancel, norm_zero, mul_zero, hnorm, Complex.norm_real,
    Real.norm_of_nonneg hq.le]
  exact ⟨hδ, by linarith⟩

end AnisotropicLocalLaws
