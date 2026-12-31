import AnisotropicLocalLaws.Eigenvalues.ExtremeEdges

/-! # From high probability to almost sure convergence

`eventually_first` and `eventually_edge_sum` give elementary edge-scale comparisons.
`ae_eventually_of_whp` transfers high probability events to eventual almost sure events
on a common probability space. `ae_tendsto_of_whp` gives almost sure convergence at a
scaled edge rate from high probability bounds.
-/

open MeasureTheory Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator

namespace AnisotropicLocalLaws

section Whp
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {p : ℕ → ℕ}
  {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ} {A : ∀ n, Matrix (Fin n) (Fin n) ℝ}
  {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ} {e he : ℕ → ℝ} {τ₀ τ τ' : ℝ}

/-- `(2c/(3π)) n s^{3/2} > 1/2` for large `n`. -/
theorem eventually_first (h0 : 0 < τ₀) (h1 : 0 < τ) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ n : ℕ in atTop, 1 / 2 < (n : ℝ) * (cntLo τ₀ τ / Real.pi) * (2 / 3 * s ^ (3 / 2 : ℝ)) := by
  have hc := cntLo_pos h0 h1
  have hpi := Real.pi_pos
  have hk : 0 < cntLo τ₀ τ / Real.pi * (2 / 3 * s ^ (3 / 2 : ℝ)) := by positivity
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop
    ((1 / 2) / (cntLo τ₀ τ / Real.pi * (2 / 3 * s ^ (3 / 2 : ℝ))))] with n hn
  rw [div_lt_iff₀ hk] at hn
  rwa [mul_assoc]

/-- `n^{ε/2} n^{-2/3} + C n^{-2/3} ≤ n^{-2/3+ε}` for large `n`. -/
theorem eventually_edge_sum {ε : ℝ} (hε : 0 < ε) (C : ℝ) : ∀ᶠ n : ℕ in atTop,
    (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (-(2 / 3) : ℝ) + C * (n : ℝ) ^ (-(2 / 3) : ℝ) ≤
      (n : ℝ) ^ (-(2 / 3) + ε) := by
  filter_upwards [eventually_one_le_natCast, eventually_le_rpow C (by positivity : 0 < ε / 2),
    eventually_le_rpow 2 (by positivity : 0 < ε / 2)] with n n1 n3 n4
  have n0 : (0 : ℝ) < n := by linarith
  have e1 : (n : ℝ) ^ (-(2 / 3) + ε) =
      (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (-(2 / 3) : ℝ) := by
    rw [← Real.rpow_add n0, ← Real.rpow_add n0]; ring_nf
  rw [e1, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  nlinarith

end Whp

/-! ### Borel-Cantelli on a common space -/

section Common
variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {T : ∀ n, Ω₀ → Ω n}

/-- **Borel-Cantelli** for events of high probability, on a common space. -/
theorem ae_eventually_of_whp (hT : ∀ n, MeasurePreserving (T n) P (μ n)) {Ξ : ∀ n, Set (Ω n)}
    (h : WHP μ Ξ) : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, T n ω ∈ Ξ n := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h 2 two_pos)
  have hs : Summable fun n : ℕ => (n : ℝ) ^ (-2 : ℝ) := Real.summable_nat_rpow.mpr (by norm_num)
  have h1 : (∑' n, P {ω | N ≤ n ∧ T n ω ∉ Ξ n}) ≠ ⊤ := by
    refine ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun n => ?_)
    by_cases hn : N ≤ n
    · have h2 : {ω | N ≤ n ∧ T n ω ∉ Ξ n} = T n ⁻¹' (Ξ n)ᶜ := by
        ext ω
        exact ⟨fun h => h.2, fun h => ⟨hn, h⟩⟩
      rw [h2]
      refine ((hT n).measure_preimage_le _).trans ?_
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (hN n hn)
    · have h2 : {ω | N ≤ n ∧ T n ω ∉ Ξ n} = ∅ := by
        ext ω
        exact ⟨fun h => hn h.1, fun h => h.elim⟩
      rw [h2, measure_empty]
      exact zero_le
  filter_upwards [ae_eventually_notMem h1] with ω hω
  filter_upwards [hω, eventually_ge_atTop N] with n h2 h3
  by_contra h4
  exact h2 ⟨h3, h4⟩

/-- If `|X_n| ≤ n^{-2/3+ε}` with high probability for every positive ε, then
`n^{2/3-ε}|X_n| → 0` almost surely for each positive ε under measure-preserving maps
from a common probability space. -/
theorem ae_tendsto_of_whp (hT : ∀ n, MeasurePreserving (T n) P (μ n)) {X : ∀ n, Ω n → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → WHP μ fun n => {ω | |X n ω| ≤ (n : ℝ) ^ (-(2 / 3) + ε)}) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n : ℝ) ^ (2 / 3 - ε) * |X n (T n ω)|) atTop (𝓝 0) := by
  filter_upwards [ae_eventually_of_whp hT (h (ε / 2) (half_pos hε))] with ω hω
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(ε / 2))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (half_pos hε)).comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ h1
  filter_upwards [hω, eventually_natCast_pos] with n h2 h0
  calc (n : ℝ) ^ (2 / 3 - ε) * |X n (T n ω)|
      ≤ (n : ℝ) ^ (2 / 3 - ε) * (n : ℝ) ^ (-(2 / 3) + ε / 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by rw [← Real.rpow_add h0]; ring_nf

/-- `n^{1/3}|x_n| → 0` gives `x_n → 0`. -/
theorem tendsto_zero_of_scaled {x : ℕ → ℝ}
    (h : Tendsto (fun n : ℕ => (n : ℝ) ^ (2 / 3 - 1 / 3 : ℝ) * |x n|) atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ h
  filter_upwards [eventually_one_le_natCast] with n hn
  rw [Real.norm_eq_abs]
  exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_rpow hn (by norm_num))

variable {p : ℕ → ℕ}
  {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ} {A : ∀ n, Matrix (Fin n) (Fin n) ℝ}
  {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ} {e he e' he' : ℕ → ℝ} {τ₀ τ τ' : ℝ}

end Common

end AnisotropicLocalLaws
