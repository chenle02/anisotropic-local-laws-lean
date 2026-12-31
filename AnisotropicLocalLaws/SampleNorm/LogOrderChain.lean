import AnisotropicLocalLaws.SampleNorm.LogOrderAsymptotics
import AnisotropicLocalLaws.SampleNorm.LogarithmicOrder
import AnisotropicLocalLaws.SampleNorm.WalkCountMajorant

/-! # Choosing logarithmic even orders

`chosenOrder` chooses an even positive order near C log n when n exceeds one.
`chosenOrder_spec` proves that it lies between C log n and C log n + 2.
-/

open Filter Topology

namespace AnisotropicLocalLaws.LogOrderChain

/-- An even positive order chosen near C log n for `n > 1`, with value two otherwise. -/
noncomputable def chosenOrder (C : ℝ) (hC : 0 < C) (n : ℕ) : ℕ :=
  if hn : 1 < n then (LogarithmicOrder.exists_even_order_log hC hn).choose else 2

/-- `chosenOrder` is even and positive and lies in `[C log n, C log n + 2]`,
for every `n > 1`. -/
theorem chosenOrder_spec {C : ℝ} (hC : 0 < C) {n : ℕ} (hn : 1 < n) :
    Even (chosenOrder C hC n) ∧ 0 < chosenOrder C hC n
      ∧ C * Real.log n ≤ (chosenOrder C hC n : ℝ)
      ∧ (chosenOrder C hC n : ℝ) ≤ C * Real.log n + 2 := by
  rw [chosenOrder, dif_pos hn]
  exact (LogarithmicOrder.exists_even_order_log hC hn).choose_spec

end AnisotropicLocalLaws.LogOrderChain
