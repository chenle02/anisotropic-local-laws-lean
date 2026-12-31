import AnisotropicLocalLaws.CovarianceEdge.CriticalAlgebra

/-! # Bounds at covariance critical points

`ky_critical_bound` bounds the reciprocal parameter by the population and aspect bounds.
`ky_critical_average_abs` bounds the absolute value of a normalized population sum.
`ky_critical_value_upper` gives a linear bound on the critical value.
-/

open scoped BigOperators

namespace AnisotropicLocalLaws

variable {ι : Type*} [Fintype ι] {p : ℕ} {s : ι → ℝ} {h S T : ℝ}

/-- A critical reciprocal parameter has absolute value at most `4 * T * S`
under the population bound `S` and the row-to-column ratio bound `T ≥ 1`. -/
theorem ky_critical_bound (hp : 0 < p) (hT : 1 ≤ T) (hS : 0 < S)
    (hup : ∀ i, |s i| ≤ S) (hN : (Fintype.card ι : ℝ) / p ≤ T)
    (hc : kyD p s h = 0) : |h| ≤ 4 * T * S := by
  have hp' : (0 : ℝ) < p := by positivity
  have hT' : 0 < T := by linarith
  have hN' : (Fintype.card ι : ℝ) ≤ T * p := (div_le_iff₀ hp').mp hN
  by_contra hh
  have hh' : 4 * T * S < |h| := lt_of_not_ge hh
  have h0 : 0 < |h| := lt_trans (by positivity) hh'
  have hsq : 0 < h ^ 2 := sq_pos_of_ne_zero (abs_pos.mp h0)
  have hgap (i : ι) : |h| / 2 ≤ |h - s i| := by
    have ha := abs_sub_abs_le_abs_sub h (s i)
    have hb := hup i
    have hs : S ≤ T * S := le_mul_of_one_le_left hS.le hT
    linarith
  have hterm (i : ι) : s i ^ 2 / (h - s i) ^ 2 ≤ 4 * S ^ 2 / h ^ 2 := by
    have hg0 : 0 < |h - s i| := (half_pos h0).trans_le (hgap i)
    have hg2 : h ^ 2 ≤ 4 * (h - s i) ^ 2 := by
      have ht := pow_le_pow_left₀ (half_pos h0).le (hgap i) 2
      rw [sq_abs, div_pow, sq_abs] at ht
      norm_num at ht
      linarith
    have hs2 : s i ^ 2 ≤ S ^ 2 := by
      have he := pow_le_pow_left₀ (abs_nonneg _) (hup i) 2
      simpa only [sq_abs] using he
    rw [div_le_div_iff₀ (sq_pos_of_ne_zero (abs_pos.mp hg0)) hsq]
    calc
      s i ^ 2 * h ^ 2 ≤ S ^ 2 * h ^ 2 := mul_le_mul_of_nonneg_right hs2 hsq.le
      _ ≤ S ^ 2 * (4 * (h - s i) ^ 2) := mul_le_mul_of_nonneg_left hg2 (sq_nonneg S)
      _ = _ := by ring
  have hb : (p : ℝ) ≤ (Fintype.card ι : ℝ) * (4 * S ^ 2 / h ^ 2) := by
    rw [← ky_critical_sum hp hc]
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hterm i))
  have hb' : (p : ℝ) ≤ T * p * (4 * S ^ 2 / h ^ 2) :=
    hb.trans (mul_le_mul_of_nonneg_right hN' (by positivity))
  rw [← mul_div_assoc, le_div_iff₀ hsq] at hb'
  have hsquare : h ^ 2 ≤ 4 * T * S ^ 2 := by nlinarith
  have hlarge : (4 * T * S) ^ 2 < h ^ 2 := by
    have ht := pow_lt_pow_left₀ hh' (by positivity : 0 ≤ 4 * T * S) (by norm_num : (2 : ℕ) ≠ 0)
    simpa only [sq_abs] using ht
  have hT2 : T ≤ T ^ 2 := by nlinarith
  nlinarith [mul_nonneg (sq_nonneg S) (show 0 ≤ T ^ 2 - T by linarith)]

/-- At a critical point, the absolute value of the normalized sum of population
fractions is at most the ratio bound `T ≥ 1`. -/
theorem ky_critical_average_abs (hp : 0 < p) (hT : 1 ≤ T)
    (hN : (Fintype.card ι : ℝ) / p ≤ T) (hc : kyD p s h = 0) :
    (p : ℝ)⁻¹ * |∑ i, s i / (h - s i)| ≤ T := by
  have hp' : (0 : ℝ) < p := by positivity
  have hn : (Fintype.card ι : ℝ) ≤ T * p := (div_le_iff₀ hp').mp hN
  have he := ky_critical_sum hp hc
  have hb : 2 * ∑ i, |s i / (h - s i)| ≤ (p : ℝ) + Fintype.card ι := by
    calc
      _ = ∑ i, 2 * |s i / (h - s i)| := Finset.mul_sum ..
      _ ≤ ∑ i, ((s i / (h - s i)) ^ 2 + 1) := by
        apply Finset.sum_le_sum
        intro i _
        nlinarith [sq_nonneg (|s i / (h - s i)| - 1), sq_abs (s i / (h - s i))]
      _ = _ := by simp only [Finset.sum_add_distrib, div_pow, he,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have ha : |∑ i, s i / (h - s i)| ≤ ∑ i, |s i / (h - s i)| :=
    Finset.abs_sum_le_sum_abs _ _
  rw [← div_eq_inv_mul, div_le_iff₀ hp']
  nlinarith [mul_le_mul_of_nonneg_right hT hp'.le]

/-- A critical value has absolute value at most `(1 + T) * |h|` under the ratio bound. -/
theorem ky_critical_value_upper (hp : 0 < p) (hT : 1 ≤ T)
    (hN : (Fintype.card ι : ℝ) / p ≤ T) (hc : kyD p s h = 0) :
    |kyX p s h| ≤ (1 + T) * |h| := by
  have he : kyX p s h = h * (1 + (p : ℝ)⁻¹ * ∑ i, s i / (h - s i)) := by
    dsimp [kyX]
    have ht : ∑ i, h * s i / (h - s i) = h * ∑ i, s i / (h - s i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [ht]
    ring
  rw [he, abs_mul]
  have ha : |1 + (p : ℝ)⁻¹ * ∑ i, s i / (h - s i)| ≤ 1 + T := by
    calc
      _ ≤ |(1 : ℝ)| + |(p : ℝ)⁻¹ * ∑ i, s i / (h - s i)| := abs_add_le _ _
      _ = 1 + (p : ℝ)⁻¹ * |∑ i, s i / (h - s i)| := by
        rw [abs_one, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (p : ℝ)⁻¹)]
      _ ≤ _ := add_le_add le_rfl (ky_critical_average_abs hp hT hN hc)
  calc
    _ ≤ |h| * (1 + T) := mul_le_mul_of_nonneg_left ha (abs_nonneg h)
    _ = _ := mul_comm _ _

end AnisotropicLocalLaws
