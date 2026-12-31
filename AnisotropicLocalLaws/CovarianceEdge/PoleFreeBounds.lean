import AnisotropicLocalLaws.CovarianceEdge.CriticalAlgebra

/-! # Differential bounds away from population poles

`ky_poles_near` preserves a pole gap in a smaller neighborhood.
`kyD_abs_le` bounds the first derivative using population and pole-distance bounds.
`ky_critical_weight_lower` and `kyDDD_negative` bound the population weight and
third derivative using the critical equation.
-/

open scoped BigOperators

namespace AnisotropicLocalLaws

variable {ι : Type*} [Fintype ι] {p : ℕ} {s : ι → ℝ} {h k d R S T : ℝ}

omit [Fintype ι] in
theorem ky_poles_near (_hd : 0 < d) (hgap : ∀ i, d ≤ |h - s i|)
    (hnear : |k - h| ≤ d / 2) : ∀ i, d / 2 ≤ |k - s i| := by
  intro i
  have ht := abs_sub_le h k (s i)
  rw [abs_sub_comm h k] at ht
  linarith [hgap i]

theorem kyD_abs_le (hp : 0 < p) (hd : 0 < d) (_hS : 0 ≤ S)
    (hup : ∀ i, |s i| ≤ S) (hgap : ∀ i, d ≤ |k - s i|)
    (hN : (Fintype.card ι : ℝ) / p ≤ T) :
    |kyD p s k| ≤ 1 + T * S ^ 2 / d ^ 2 := by
  have hp' : (0 : ℝ) < p := by positivity
  have hd2 : 0 < d ^ 2 := sq_pos_of_pos hd
  have hterm (i : ι) : s i ^ 2 / (k - s i) ^ 2 ≤ S ^ 2 / d ^ 2 := by
    have hden : d ^ 2 ≤ (k - s i) ^ 2 := by
      have he := pow_le_pow_left₀ hd.le (hgap i) 2
      simpa only [sq_abs] using he
    have hs : s i ^ 2 ≤ S ^ 2 := by
      have he := pow_le_pow_left₀ (abs_nonneg _) (hup i) 2
      simpa only [sq_abs] using he
    exact (div_le_div_of_nonneg_left (sq_nonneg _) hd2 hden).trans
      (div_le_div_of_nonneg_right hs hd2.le)
  have hsum : ∑ i, s i ^ 2 / (k - s i) ^ 2 ≤
      (Fintype.card ι : ℝ) * (S ^ 2 / d ^ 2) := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hterm i))
  have hb : (p : ℝ)⁻¹ * ∑ i, s i ^ 2 / (k - s i) ^ 2 ≤ T * S ^ 2 / d ^ 2 := by
    calc
      _ ≤ (p : ℝ)⁻¹ * ((Fintype.card ι : ℝ) * (S ^ 2 / d ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = ((Fintype.card ι : ℝ) / p) * (S ^ 2 / d ^ 2) := by ring
      _ ≤ T * (S ^ 2 / d ^ 2) := mul_le_mul_of_nonneg_right hN (by positivity)
      _ = _ := by ring
  have hn : 0 ≤ (p : ℝ)⁻¹ * ∑ i, s i ^ 2 / (k - s i) ^ 2 := by positivity
  dsimp [kyD]
  calc
    _ ≤ |(1 : ℝ)| + |(p : ℝ)⁻¹ * ∑ i, s i ^ 2 / (k - s i) ^ 2| := abs_sub _ _
    _ = 1 + (p : ℝ)⁻¹ * ∑ i, s i ^ 2 / (k - s i) ^ 2 := by rw [abs_one, abs_of_nonneg hn]
    _ ≤ _ := add_le_add le_rfl hb

theorem ky_critical_weight_lower (hp : 0 < p) (hd : 0 < d)
    (hgap : ∀ i, d ≤ |h - s i|) (hc : kyD p s h = 0) :
    d ^ 2 * p ≤ ∑ i, s i ^ 2 := by
  have hd2 : 0 < d ^ 2 := sq_pos_of_pos hd
  have hterm (i : ι) : s i ^ 2 / (h - s i) ^ 2 ≤ s i ^ 2 / d ^ 2 := by
    apply div_le_div_of_nonneg_left (sq_nonneg _) hd2
    have he := pow_le_pow_left₀ hd.le (hgap i) 2
    simpa only [sq_abs] using he
  have hb := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hterm i)
  rw [ky_critical_sum hp hc, ← Finset.sum_div, le_div_iff₀ hd2] at hb
  nlinarith

/-- The third derivative is bounded above by `-6 * d² / R⁴` when the base point
is critical with pole gap `d` and the evaluation point has pole distances at most `R`. -/
theorem kyDDD_negative (hp : 0 < p) (hd : 0 < d) (hR : 0 < R)
    (hgap : ∀ i, d ≤ |h - s i|) (hc : kyD p s h = 0)
    (hkn : ∀ i, k - s i ≠ 0) (hkup : ∀ i, |k - s i| ≤ R) :
    kyDDD p s k ≤ -(6 * d ^ 2 / R ^ 4) := by
  have hp' : (0 : ℝ) < p := by positivity
  have hR4 : 0 < R ^ 4 := by positivity
  have hterm (i : ι) : s i ^ 2 / R ^ 4 ≤ s i ^ 2 / (k - s i) ^ 4 := by
    have hki := hkn i
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity : 0 < (k - s i) ^ 4)
    have he := pow_le_pow_left₀ (abs_nonneg _) (hkup i) 4
    rw [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ (k - s i) ^ 4)] at he
    exact he
  have hb := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hterm i)
  rw [← Finset.sum_div] at hb
  have hweight := ky_critical_weight_lower hp hd hgap hc
  have hsum : d ^ 2 * p / R ^ 4 ≤ ∑ i, s i ^ 2 / (k - s i) ^ 4 :=
    (div_le_div_of_nonneg_right hweight hR4.le).trans hb
  dsimp [kyDDD]
  have hpne : (p : ℝ) ≠ 0 := ne_of_gt hp'
  have he : -(6 * d ^ 2 / R ^ 4) = -6 * (p : ℝ)⁻¹ * (d ^ 2 * p / R ^ 4) := by
    field_simp
  rw [he]
  exact mul_le_mul_of_nonpos_left hsum
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))

end AnisotropicLocalLaws
