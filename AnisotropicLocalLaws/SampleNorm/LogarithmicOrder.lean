import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Even moment orders near a real target

`exists_even_order` chooses a positive even integer between L and L + 2 for positive L.
`exists_even_order_log` applies this to the target C log n for positive C and `n > 1`.
-/

namespace AnisotropicLocalLaws.LogarithmicOrder

/-- Every positive real L has a positive even integer k with `L ≤ k ≤ L + 2`. -/
theorem exists_even_order {L : ℝ} (hL : 0 < L) :
    ∃ k : ℕ, Even k ∧ 0 < k ∧ L ≤ (k : ℝ) ∧ (k : ℝ) ≤ L + 2 := by
  refine ⟨2 * ⌈L / 2⌉₊, ⟨⌈L / 2⌉₊, by ring⟩, ?_, ?_, ?_⟩
  · have : 0 < ⌈L / 2⌉₊ := Nat.ceil_pos.mpr (by positivity)
    omega
  · have h := Nat.le_ceil (L / 2)
    push_cast
    linarith
  · have h := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ L / 2)
    push_cast
    linarith

/-- For positive C and `n > 1`, choose a positive even k in `[C log n, C log n + 2]`. -/
theorem exists_even_order_log {C : ℝ} {n : ℕ} (hC : 0 < C) (hn : 1 < n) :
    ∃ k : ℕ, Even k ∧ 0 < k ∧ C * Real.log n ≤ (k : ℝ)
      ∧ (k : ℝ) ≤ C * Real.log n + 2 := by
  refine exists_even_order ?_
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  positivity

end AnisotropicLocalLaws.LogarithmicOrder
