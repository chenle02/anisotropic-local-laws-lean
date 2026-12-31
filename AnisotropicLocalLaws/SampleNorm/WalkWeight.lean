import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Normalization of walk weights

`walk_weight_identity` rearranges a monomial using nonnegative integer exponents.
`walk_weight_le` bounds the normalized factors using dimension and variance constraints.
`walk_weight_bound` combines the identity and inequality into a bound on the original weight.
-/

namespace AnisotropicLocalLaws.WalkWeight

/-- For nonzero n and q, rewrite the walk monomial as
`N₀^{a+1} n^{-(a+b)} q^c = N₀(N₀/n)^a q^{2b+c}(1/(nq²))^b`. -/
theorem walk_weight_identity (N₀ n q : ℝ) (a b c : ℕ) (hn : n ≠ 0) (hq : q ≠ 0) :
    N₀ ^ (a + 1) * (n ^ (a + b))⁻¹ * q ^ c
      = N₀ * (N₀ / n) ^ a * q ^ (2 * b + c) * (1 / (n * q ^ 2)) ^ b := by
  rw [one_div, inv_pow, mul_pow, div_pow, ← pow_mul, pow_add]
  field_simp
  ring

/-- If `N₀/n ≤ Casp`, `Casp ≥ 1`, `nq² ≥ 1` and `a ≤ m`, with positive n and q
and nonnegative N₀, the normalized walk weight is at most `N₀ Casp^m q^{2b+c}`. -/
theorem walk_weight_le (N₀ n q Casp : ℝ) (a b c m : ℕ)
    (hN₀ : 0 ≤ N₀) (hn : 0 < n) (hq : 0 < q)
    (hasp : N₀ / n ≤ Casp) (hasp1 : 1 ≤ Casp)
    (hnq : 1 ≤ n * q ^ 2) (ham : a ≤ m) :
    N₀ * (N₀ / n) ^ a * q ^ (2 * b + c) * (1 / (n * q ^ 2)) ^ b
      ≤ N₀ * Casp ^ m * q ^ (2 * b + c) := by
  have hqp : (0 : ℝ) < q ^ (2 * b + c) := by positivity
  have hratio : (N₀ / n) ^ a ≤ Casp ^ a :=
    pow_le_pow_left₀ (by positivity) hasp a
  have hlift : Casp ^ a ≤ Casp ^ m := pow_le_pow_right₀ hasp1 ham
  have hnqpos : (0 : ℝ) < n * q ^ 2 := by positivity
  have hsmall : (1 / (n * q ^ 2)) ^ b ≤ 1 := by
    refine pow_le_one₀ (by positivity) ?_
    rw [div_le_one hnqpos]
    exact hnq
  have hsmall0 : (0 : ℝ) ≤ (1 / (n * q ^ 2)) ^ b := by positivity
  calc N₀ * (N₀ / n) ^ a * q ^ (2 * b + c) * (1 / (n * q ^ 2)) ^ b
      ≤ N₀ * (N₀ / n) ^ a * q ^ (2 * b + c) * 1 :=
        mul_le_mul_of_nonneg_left hsmall (by positivity)
    _ = N₀ * (N₀ / n) ^ a * q ^ (2 * b + c) := by ring
    _ ≤ N₀ * Casp ^ m * q ^ (2 * b + c) := by
        refine mul_le_mul_of_nonneg_right ?_ hqp.le
        exact mul_le_mul_of_nonneg_left (le_trans hratio hlift) hN₀

/-- Under the dimension and variance constraints, the original walk monomial
is at most `N₀ Casp^m q^{2b+c}`. -/
theorem walk_weight_bound (N₀ n q Casp : ℝ) (a b c m : ℕ)
    (hN₀ : 0 ≤ N₀) (hn : 0 < n) (hq : 0 < q)
    (hasp : N₀ / n ≤ Casp) (hasp1 : 1 ≤ Casp)
    (hnq : 1 ≤ n * q ^ 2) (ham : a ≤ m) :
    N₀ ^ (a + 1) * (n ^ (a + b))⁻¹ * q ^ c
      ≤ N₀ * Casp ^ m * q ^ (2 * b + c) := by
  rw [walk_weight_identity N₀ n q a b c hn.ne' hq.ne']
  exact walk_weight_le N₀ n q Casp a b c m hN₀ hn hq hasp hasp1 hnq ham

end AnisotropicLocalLaws.WalkWeight
