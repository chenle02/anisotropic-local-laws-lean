import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Logarithmic moment orders and polynomial decay

`isLittleO_log_affine_rpow` compares an affine logarithm with a positive power.
`tendsto_log_affine_pow_mul_rpow_neg` gives the resulting decay for powers of that logarithm.
`tendsto_cube_mul` proves `k_n³ q_n → 0` for logarithmic k and polynomially decaying q.
`eventually_cube_mul_le_half` bounds this product between zero and one half eventually.
-/

open Filter Asymptotics

open scoped Topology

namespace AnisotropicLocalLaws.LogOrderAsymptotics

/-- For every positive r, `C log x + c = o(x^r)` as x tends to infinity. -/
theorem isLittleO_log_affine_rpow (C c : ℝ) {r : ℝ} (hr : 0 < r) :
    (fun x : ℝ => C * Real.log x + c) =o[atTop] fun x : ℝ => x ^ r := by
  refine IsLittleO.add ((isLittleO_log_rpow_atTop hr).const_mul_left C) ?_
  rw [isLittleO_const_left]
  right
  simpa [Function.comp_def, Real.norm_eq_abs] using
    tendsto_abs_atTop_atTop.comp (tendsto_rpow_atTop hr)

/-- For positive φ and positive integer m, `(C log x + c)^m x^{-φ}` tends to zero. -/
theorem tendsto_log_affine_pow_mul_rpow_neg (C c : ℝ) {φ : ℝ} (hφ : 0 < φ)
    {m : ℕ} (hm : 0 < m) :
    Tendsto (fun x : ℝ => (C * Real.log x + c) ^ m * x ^ (-φ)) atTop (𝓝 0) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hr : 0 < φ / m := by positivity
  have h2 := (isLittleO_log_affine_rpow C c hr).pow hm
  have h3 : (fun x : ℝ => (x ^ (φ / m)) ^ m) =ᶠ[atTop] fun x : ℝ => x ^ φ := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [← Real.rpow_natCast (x ^ (φ / m)) m, ← Real.rpow_mul hx,
      div_mul_cancel₀ _ hm0.ne']
  have h4 := (h2.trans_eventuallyEq h3).tendsto_div_nhds_zero
  refine h4.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  rw [Real.rpow_neg hx, div_eq_mul_inv]

/-- The sequence `(C log n + c)^m n^{-φ}` tends to zero for positive φ and m. -/
theorem tendsto_natCast_log_affine_pow_mul_rpow_neg (C c : ℝ) {φ : ℝ} (hφ : 0 < φ)
    {m : ℕ} (hm : 0 < m) :
    Tendsto (fun n : ℕ => (C * Real.log n + c) ^ m * (n : ℝ) ^ (-φ)) atTop (𝓝 0) :=
  (tendsto_log_affine_pow_mul_rpow_neg C c hφ hm).comp tendsto_natCast_atTop_atTop

/-- If natural moment orders satisfy `k_n ≤ C log n + 2` and `0 ≤ q_n ≤ n^{-φ}`
eventually, with `φ > 0`, then `k_n³ q_n → 0`. -/
theorem tendsto_cube_mul {k : ℕ → ℕ} {q : ℕ → ℝ} {C φ : ℝ} (hφ : 0 < φ)
    (hk : ∀ᶠ n in atTop, (k n : ℝ) ≤ C * Real.log n + 2)
    (hq0 : ∀ᶠ n in atTop, 0 ≤ q n)
    (hq : ∀ᶠ n in atTop, q n ≤ (n : ℝ) ^ (-φ)) :
    Tendsto (fun n : ℕ => (k n : ℝ) ^ 3 * q n) atTop (𝓝 0) := by
  refine squeeze_zero' (hq0.mono fun n h => mul_nonneg (by positivity) h) ?_
    (tendsto_natCast_log_affine_pow_mul_rpow_neg C 2 hφ (m := 3) (by norm_num))
  filter_upwards [hk, hq0, hq] with n hkn hq0n hqn
  have hcube : (k n : ℝ) ^ 3 ≤ (C * Real.log n + 2) ^ 3 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hkn 3
  exact mul_le_mul hcube hqn hq0n (le_trans (by positivity) hcube)

/-- Under logarithmic order and polynomial decay bounds,
`0 ≤ k_n³ q_n ≤ 1/2` for all sufficiently large n. -/
theorem eventually_cube_mul_le_half {k : ℕ → ℕ} {q : ℕ → ℝ} {C φ : ℝ} (hφ : 0 < φ)
    (hk : ∀ᶠ n in atTop, (k n : ℝ) ≤ C * Real.log n + 2)
    (hq0 : ∀ᶠ n in atTop, 0 ≤ q n)
    (hq : ∀ᶠ n in atTop, q n ≤ (n : ℝ) ^ (-φ)) :
    ∀ᶠ n in atTop, 0 ≤ (k n : ℝ) ^ 3 * q n ∧ (k n : ℝ) ^ 3 * q n ≤ 1 / 2 := by
  have hlim := tendsto_cube_mul hφ hk hq0 hq
  filter_upwards [hq0, hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with n hq0n hlt
  exact ⟨mul_nonneg (by positivity) hq0n, le_of_lt hlt⟩

end AnisotropicLocalLaws.LogOrderAsymptotics
