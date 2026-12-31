import AnisotropicLocalLaws.LinearStatistics.HighProbability
import AnisotropicLocalLaws.LocalLaw.EdgeConstants
import AnisotropicLocalLaws.LocalLaw.FullSpectrum
import AnisotropicLocalLaws.LocalLaw.OutsideSpectrum

/-! # Smaller regularity parameters and quantitative bounds

`smallTau` chooses the minimum of τ and τ₀²/25.
`smallTau_spec` gives the resulting numerical bounds needed for spectral and
linear-statistics estimates. `RegBulk.mono_tau` preserves bulk regularity
when the regularity parameter decreases.
-/

open MeasureTheory Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u v

namespace AnisotropicLocalLaws

/-! ### Bounds from a smaller regularity parameter -/

/-- The parameter `min τ (τ₀²/25)`. -/
noncomputable def smallTau (τ₀ τ : ℝ) : ℝ := min τ (τ₀ ^ 2 / 25)

theorem smallTau_pos {τ₀ τ : ℝ} (h0 : 0 < τ₀) (hτ : 0 < τ) : 0 < smallTau τ₀ τ :=
  lt_min hτ (by positivity)

/-- If `0 < τ₀ ≤ 1` and `0 < τ ≤ τ₀²/25`, then τ is at most 1/25 and its inverse
bounds the stated spectral radius and linear-statistics constants. -/
theorem smallTau_spec {τ₀ τ : ℝ} (h0 : 0 < τ₀) (h01 : τ₀ ≤ 1) (hτ : 0 < τ) (h : τ ≤ τ₀ ^ 2 / 25) :
    τ ≤ 1 / 25 ∧ τ₀⁻¹ + τ₀⁻¹ * (covCZ τ₀ + 1) ^ 2 ≤ τ⁻¹ ∧ lssC0 τ₀ + 1 ≤ τ⁻¹ := by
  have h1 : τ₀ ^ 2 ≤ 1 := pow_le_one₀ h0.le h01
  have hi : 25 * τ₀⁻¹ ^ 2 ≤ τ⁻¹ := by
    refine le_trans (le_of_eq ?_) (inv_anti₀ hτ h)
    rw [inv_div, inv_pow, div_eq_mul_inv]
  set T := τ₀⁻¹ with hT
  have hT1 : 1 ≤ T := (one_le_inv₀ h0).mpr h01
  have hs0 := Real.sqrt_nonneg (1 + T)
  have hs2 : √(1 + T) ^ 2 = 1 + T := Real.sq_sqrt (by linarith)
  have hs : √(1 + T) ≤ 3 / 2 * T := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  refine ⟨by linarith, le_trans ?_ hi, le_trans ?_ hi⟩
  · have e : T + T * (covCZ τ₀ + 1) ^ 2 = 9 * T + 4 * T ^ 2 + 8 * (T * √(1 + T)) := by
      unfold covCZ
      rw [← hT]
      linear_combination 4 * T * hs2
    have h2 : T * √(1 + T) ≤ T * (3 / 2 * T) := mul_le_mul_of_nonneg_left hs (by linarith)
    rw [e]
    nlinarith
  · unfold lssC0
    rw [← hT]
    nlinarith

theorem RegBulk.mono_tau {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
    {B : Matrix p p ℝ} {A : Matrix n n ℝ} {l u τ τ₁ : ℝ} {c : ℝ → ℝ} (h : RegBulk B A l u τ c)
    (h1 : τ₁ ≤ τ) : RegBulk B A l u τ₁ c :=
  { h with length := h1.trans h.length }

end AnisotropicLocalLaws
