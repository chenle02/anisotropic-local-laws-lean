import AnisotropicLocalLaws.Comparison.Derivatives

/-! # Derivative growth along an entry replacement line

`abs_iteratedDeriv_im_J_line_le` bounds diagonal derivatives at any point of the line.
`growth_s_diag` expresses normalized diagonal derivative bounds as a growth estimate.
`growth_mn_sub` does the same for a centered normalized trace.
-/


open Finset
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section Line
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ} {z : ℂ}

/-- A diagonal imaginary-part derivative bound at any point of an entry replacement line. -/
theorem abs_iteratedDeriv_im_J_line_le (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im)
    (Z : Matrix n p ℝ) (μ : n) (i : p) (a : Idx p n) (t₀ : ℝ) {b : ℝ}
    (hb : ∀ x y, ‖Jmat B A z (replaceRealEntry Z μ i t₀) x y‖ ≤ b) (k : ℕ) :
    |iteratedDeriv k (fun t => (Jmat B A z (replaceRealEntry Z μ i t) a a).im) t₀| ≤
      (k + 1).factorial * (2 * b) ^ k * max (Jmat B A z (replaceRealEntry Z μ i t₀) a a).im
        (max (Jmat B A z (replaceRealEntry Z μ i t₀) (lab1 i) (lab1 i)).im
          (Jmat B A z (replaceRealEntry Z μ i t₀) (lab2 μ) (lab2 μ)).im) := by
  have h := abs_iteratedDeriv_im_J_le hB hA hz (replaceRealEntry Z μ i t₀) μ i a hb k
  simpa only [replace_replace, replaceRealEntry_at] using h

/-- A positive-order normalized trace derivative bound at any point of an entry replacement line. -/
theorem norm_iteratedDeriv_mn_line_succ_le (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im)
    (Z : Matrix n p ℝ) (μ : n) (i : p) (t₀ : ℝ) {b : ℝ}
    (hb : ∀ x y, ‖Jmat B A z (replaceRealEntry Z μ i t₀) x y‖ ≤ b) (m : ℕ) :
    ‖iteratedDeriv (m + 1) (fun t => mn B A z (replaceRealEntry Z μ i t)) t₀‖ ≤
      (m + 1).factorial * (2 * (2 * b) ^ m) *
        max ((Jmat B A z (replaceRealEntry Z μ i t₀) (lab1 i) (lab1 i)).im /
            (Fintype.card n * z.im))
          ((Jmat B A z (replaceRealEntry Z μ i t₀) (lab2 μ) (lab2 μ)).im /
            (Fintype.card n * z.im)) := by
  have h := norm_iteratedDeriv_mn_succ_le hB hA hz (replaceRealEntry Z μ i t₀) μ i hb m
  simpa only [replace_replace, replaceRealEntry_at] using h

/-- The constants of `growth_s_diag`. -/
def cImD (k : ℕ) : ℝ := ((k + 1).factorial : ℝ) * 2 ^ k

theorem cImD_nonneg (k : ℕ) : 0 ≤ cImD k := by unfold cImD; positivity

/-- `s_a = Im J_{aa} / (nη)` along the line, in the form `Growth`, of size `max(s_a, s_i, s_μ)`. -/
theorem growth_s_diag (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) (μ : n)
    (i : p) (a : Idx p n) (t₀ : ℝ) {b : ℝ}
    (hb : ∀ x y, ‖Jmat B A z (replaceRealEntry Z μ i t₀) x y‖ ≤ b) :
    Growth (fun t => (Jmat B A z (replaceRealEntry Z μ i t) a a).im / (Fintype.card n * z.im))
      t₀ b (max ((Jmat B A z (replaceRealEntry Z μ i t₀) a a).im / (Fintype.card n * z.im))
        (max ((Jmat B A z (replaceRealEntry Z μ i t₀) (lab1 i) (lab1 i)).im /
            (Fintype.card n * z.im))
          ((Jmat B A z (replaceRealEntry Z μ i t₀) (lab2 μ) (lab2 μ)).im /
            (Fintype.card n * z.im)))) cImD := by
  have hc : (0 : ℝ) ≤ Fintype.card n * z.im := by positivity
  refine ⟨fun k => (im_J_line_contDiff hB hA hz Z μ i a k).div_const _, fun k => ?_⟩
  have h := abs_iteratedDeriv_im_J_line_le hB hA hz Z μ i a t₀ hb k
  have e : iteratedDeriv k (fun t => (Jmat B A z (replaceRealEntry Z μ i t) a a).im /
      (Fintype.card n * z.im)) t₀ = iteratedDeriv k (fun t =>
        (Jmat B A z (replaceRealEntry Z μ i t) a a).im) t₀ / (Fintype.card n * z.im) := by
    simp only [div_eq_mul_inv, mul_comm _ ((Fintype.card n * z.im : ℝ)⁻¹)]
    exact iteratedDeriv_const_mul_field _ _
  rw [e, norm_div, Real.norm_of_nonneg hc, Real.norm_eq_abs,
    max_div_div_right hc, max_div_div_right hc]
  refine (div_le_div_of_nonneg_right h hc).trans (le_of_eq ?_)
  rw [cImD, mul_pow]; ring

/-- `m_n - c` along the line, in the form `Growth`, of size `‖m_n - c‖ + max(s_i, s_μ)`. -/
theorem growth_mn_sub (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) (μ : n)
    (i : p) (c : ℂ) (t₀ : ℝ) {b : ℝ} (hb1 : 1 ≤ b)
    (hb : ∀ x y, ‖Jmat B A z (replaceRealEntry Z μ i t₀) x y‖ ≤ b) :
    Growth (fun t => mn B A z (replaceRealEntry Z μ i t) - c) t₀ b
      (‖mn B A z (replaceRealEntry Z μ i t₀) - c‖ +
        max ((Jmat B A z (replaceRealEntry Z μ i t₀) (lab1 i) (lab1 i)).im /
            (Fintype.card n * z.im))
          ((Jmat B A z (replaceRealEntry Z μ i t₀) (lab2 μ) (lab2 μ)).im /
            (Fintype.card n * z.im))) cJ := by
  set S := max ((Jmat B A z (replaceRealEntry Z μ i t₀) (lab1 i) (lab1 i)).im /
      (Fintype.card n * z.im))
    ((Jmat B A z (replaceRealEntry Z μ i t₀) (lab2 μ) (lab2 μ)).im / (Fintype.card n * z.im))
    with hS
  have hS0 : 0 ≤ S :=
    (div_nonneg (im_J_diag_nonneg hB hA hz _ _) (by positivity)).trans (le_max_left _ _)
  have hcd := mn_line_contDiff hB hA hz Z μ i
  refine ⟨fun k => (hcd k).sub contDiff_const, fun k => ?_⟩
  rcases k with _ | m
  · simpa [cJ] using hS0
  · have h := norm_iteratedDeriv_mn_line_succ_le hB hA hz Z μ i t₀ hb m
    have e : iteratedDeriv (m + 1) (fun t => mn B A z (replaceRealEntry Z μ i t) - c) t₀ =
        iteratedDeriv (m + 1) (fun t => mn B A z (replaceRealEntry Z μ i t)) t₀ := by
      rw [iteratedDeriv_fun_sub (hcd (m + 1)).contDiffAt contDiff_const.contDiffAt,
        iteratedDeriv_const, ite_eq_right (Nat.succ_ne_zero m), sub_zero]
    rw [e]
    refine h.trans ?_
    have hf : (0 : ℝ) ≤ cJ (m + 1) := cJ_nonneg _
    calc _ = cJ (m + 1) * b ^ m * S := by rw [cJ, mul_pow]; ring
      _ ≤ cJ (m + 1) * b ^ (m + 1) * (‖mn B A z (replaceRealEntry Z μ i t₀) - c‖ + S) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb1 (Nat.le_succ m)) hf)
            (le_add_of_nonneg_left (norm_nonneg _)) hS0 (by positivity)

end Line

end AnisotropicLocalLaws
