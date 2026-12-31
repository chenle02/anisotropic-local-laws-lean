import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Choose.Bounds

/-! # Scalar majorants for walk counts and weights

`walk_count_majorant` bounds a binomial walk-count expression by `2^k k^{3s}`.
`geom_range_le_two` bounds finite geometric sums with ratio between zero and one half.
`assembled_term` regroups the count and weight factors.
`trace_moment_display` bounds a nonnegative scalar satisfying the resulting geometric estimate.
-/

namespace AnisotropicLocalLaws.WalkCountMajorant

/-- For `v ≥ 1` and `k + 2 = 2v + s`,
`choose(k, 2v - 2) v^{2s} 2^{2v - 2} ≤ 2^k k^{3s}`. -/
theorem walk_count_majorant (k v s : ℕ) (hv : 1 ≤ v) (hk : k + 2 = 2 * v + s) :
    (k.choose (2 * v - 2) : ℝ) * (v : ℝ) ^ (2 * s) * 2 ^ (2 * v - 2)
      ≤ 2 ^ k * (k : ℝ) ^ (3 * s) := by
  have hsk : s ≤ k := by omega
  have hks : k - s = 2 * v - 2 := by omega
  have hchooseNat : k.choose (2 * v - 2) ≤ k ^ s := by
    rw [← hks, Nat.choose_symm hsk]
    exact Nat.choose_le_pow k s
  have hchoose : (k.choose (2 * v - 2) : ℝ) ≤ (k : ℝ) ^ s := by exact_mod_cast hchooseNat
  have hvk : (v : ℝ) ^ (2 * s) ≤ (k : ℝ) ^ (2 * s) := by
    rcases Nat.eq_zero_or_pos s with hs | hs
    · subst hs; norm_num
    · refine pow_le_pow_left₀ (by positivity) ?_ _
      have hvle : v ≤ k := by omega
      exact_mod_cast hvle
  have htwo : (2 : ℝ) ^ (2 * v - 2) ≤ 2 ^ k :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hsum : s + 2 * s = 3 * s := by ring
  have hexp : (k : ℝ) ^ s * (k : ℝ) ^ (2 * s) = (k : ℝ) ^ (3 * s) := by
    rw [← pow_add, hsum]
  calc (k.choose (2 * v - 2) : ℝ) * (v : ℝ) ^ (2 * s) * 2 ^ (2 * v - 2)
      ≤ (k : ℝ) ^ s * (k : ℝ) ^ (2 * s) * 2 ^ k := by
        have hfirst : (k.choose (2 * v - 2) : ℝ) * (v : ℝ) ^ (2 * s)
            ≤ (k : ℝ) ^ s * (k : ℝ) ^ (2 * s) :=
          mul_le_mul hchoose hvk (by positivity) (by positivity)
        exact mul_le_mul hfirst htwo (by positivity) (by positivity)
    _ = 2 ^ k * (k : ℝ) ^ (3 * s) := by rw [hexp]; ring

/-- For `0 ≤ x ≤ 1/2`, every finite sum `∑_{s < m} x^s` is at most two. -/
theorem geom_range_le_two {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) (m : ℕ) :
    ∑ s ∈ Finset.range m, x ^ s ≤ 2 := by
  have hlt : x < 1 := by linarith
  have hden : (0 : ℝ) < 1 - x := by linarith
  have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := m) hx0 hlt
  rw [← Finset.range_eq_Ico] at h
  simp only [pow_zero] at h
  refine h.trans ?_
  rw [div_le_iff₀ hden]
  linarith

/-- For nonnegative C, `(2√C)^{2m} = 2^{2m} C^m`. -/
theorem two_sqrt_pow (C : ℝ) (hC : 0 ≤ C) (m : ℕ) :
    (2 * Real.sqrt C) ^ (2 * m) = 2 ^ (2 * m) * C ^ m := by
  rw [mul_pow, pow_mul (Real.sqrt C) 2 m, Real.sq_sqrt hC]

/-- Regrouping count and weight factors gives
`(2^{2m} k^{3s})(N₀ Casp^m q^s) = N₀(2√Casp)^{2m}(k³q)^s` for nonnegative Casp. -/
theorem assembled_term (N₀ Casp q : ℝ) (k m s : ℕ) (hCasp : 0 ≤ Casp) :
    (2 ^ (2 * m) * (k : ℝ) ^ (3 * s)) * (N₀ * Casp ^ m * q ^ s)
      = N₀ * (2 * Real.sqrt Casp) ^ (2 * m) * (((k : ℝ) ^ 3 * q) ^ s) := by
  rw [two_sqrt_pow Casp hCasp m, mul_pow, ← pow_mul]
  ring

/-- A quantity bounded by M times a finite geometric sum is at most 2M
when M is nonnegative and the ratio lies in `[0, 1/2]`. -/
theorem trace_moment_geometric_majorant {T M x : ℝ} {m : ℕ}
    (hM : 0 ≤ M) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2)
    (hT : T ≤ M * ∑ s ∈ Finset.range m, x ^ s) :
    T ≤ 2 * M := by
  refine hT.trans ?_
  have h := geom_range_le_two hx0 hx m
  calc M * ∑ s ∈ Finset.range m, x ^ s ≤ M * 2 := mul_le_mul_of_nonneg_left h hM
    _ = 2 * M := by ring

/-- A nonnegative scalar T bounded by the geometric expression with ratio `k³q ∈ [0, 1/2]`
satisfies `0 ≤ T ≤ 2N₀(2√Casp)^k` for nonnegative N₀. -/
theorem trace_moment_display {T N₀ Casp q : ℝ} {k m : ℕ}
    (hT0 : 0 ≤ T) (hN₀ : 0 ≤ N₀)
    (hx0 : 0 ≤ (k : ℝ) ^ 3 * q) (hx : (k : ℝ) ^ 3 * q ≤ 1 / 2)
    (hT : T ≤ N₀ * (2 * Real.sqrt Casp) ^ k
            * ∑ s ∈ Finset.range m, ((k : ℝ) ^ 3 * q) ^ s) :
    0 ≤ T ∧ T ≤ 2 * (N₀ * (2 * Real.sqrt Casp) ^ k) := by
  refine ⟨hT0, trace_moment_geometric_majorant ?_ hx0 hx hT⟩
  exact mul_nonneg hN₀ (pow_nonneg (by positivity) k)

end AnisotropicLocalLaws.WalkCountMajorant
