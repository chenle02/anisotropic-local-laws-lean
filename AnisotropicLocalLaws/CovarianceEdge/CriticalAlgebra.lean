import AnisotropicLocalLaws.CovarianceEdge.Calculus

/-! # Identities at covariance critical points

`ky_critical_sum` and `ky_critical_value` express the critical equation and its value.
`ky_critical_difference` expresses the difference of critical values as a sum of squares.
`ky_critical_value_lower` bounds the value for a nonnegative bounded population.
-/

open scoped BigOperators

namespace AnisotropicLocalLaws

variable {ι : Type*} [Fintype ι] {p : ℕ} {s : ι → ℝ} {h g : ℝ}

theorem ky_critical_sum (hp : 0 < p) (hc : kyD p s h = 0) :
    ∑ i, s i ^ 2 / (h - s i) ^ 2 = (p : ℝ) := by
  have hp' : (p : ℝ) ≠ 0 := by positivity
  dsimp [kyD] at hc
  field_simp at hc
  linarith

/-- At an admissible critical point, the value is `h² p⁻¹ ∑ sᵢ/(h - sᵢ)²`. -/
theorem ky_critical_value (_hp : 0 < p) (hs : ∀ i, h - s i ≠ 0)
    (hc : kyD p s h = 0) :
    kyX p s h = h ^ 2 * (p : ℝ)⁻¹ * ∑ i, s i / (h - s i) ^ 2 := by
  have he : (p : ℝ)⁻¹ * ∑ i, s i ^ 2 / (h - s i) ^ 2 = 1 := by
    dsimp [kyD] at hc
    linarith
  calc
    kyX p s h = h * ((p : ℝ)⁻¹ * ∑ i, s i ^ 2 / (h - s i) ^ 2) +
        (p : ℝ)⁻¹ * ∑ i, h * s i / (h - s i) := by rw [he, mul_one]; rfl
    _ = (p : ℝ)⁻¹ * (h * ∑ i, s i ^ 2 / (h - s i) ^ 2 +
        ∑ i, h * s i / (h - s i)) := by ring
    _ = (p : ℝ)⁻¹ * ∑ i,
        (h * (s i ^ 2 / (h - s i) ^ 2) + h * s i / (h - s i)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = (p : ℝ)⁻¹ * ∑ i, h ^ 2 * (s i / (h - s i) ^ 2) := by
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      field_simp [hs i]
      ring
    _ = h ^ 2 * (p : ℝ)⁻¹ * ∑ i, s i / (h - s i) ^ 2 := by
      rw [← Finset.mul_sum]
      ring

/-- The difference of two admissible critical values is the parameter difference
times half a normalized sum of squares. -/
theorem ky_critical_difference (hp : 0 < p) (hs : ∀ i, h - s i ≠ 0)
    (gs : ∀ i, g - s i ≠ 0) (hc : kyD p s h = 0) (gc : kyD p s g = 0) :
    kyX p s h - kyX p s g = (h - g) / 2 * (p : ℝ)⁻¹ *
      ∑ i, (s i / (h - s i) - s i / (g - s i)) ^ 2 := by
  have hsum := ky_critical_sum hp hc
  have gsum := ky_critical_sum hp gc
  have hp' : (p : ℝ) ≠ 0 := by positivity
  have he (i : ι) :
      (h - g) / 2 * (s i / (h - s i) - s i / (g - s i)) ^ 2 =
      (h - g) / 2 * (s i ^ 2 / (h - s i) ^ 2 + s i ^ 2 / (g - s i) ^ 2) +
        (h * s i / (h - s i) - g * s i / (g - s i)) := by
    field_simp [hs i, gs i]
    ring
  have hh := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => he i)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hsum, gsum] at hh
  have hh' := congrArg (fun t : ℝ => (p : ℝ)⁻¹ * t) hh
  dsimp [kyX]
  field_simp at hh' ⊢
  nlinarith

/-- For population eigenvalues in `[0, S]`, an admissible critical value is at least `h²/S`. -/
theorem ky_critical_value_lower (hp : 0 < p) {S : ℝ} (hS : 0 < S)
    (hpos : ∀ i, 0 ≤ s i) (hup : ∀ i, s i ≤ S)
    (hs : ∀ i, h - s i ≠ 0) (hc : kyD p s h = 0) :
    h ^ 2 / S ≤ kyX p s h := by
  have hp' : (0 : ℝ) < p := by positivity
  have he := ky_critical_sum hp hc
  have hb : ∑ i, s i ^ 2 / (h - s i) ^ 2 ≤
      S * ∑ i, s i / (h - s i) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith [hpos i, hup i]) (sq_nonneg _)
  rw [he] at hb
  rw [ky_critical_value hp hs hc, div_le_iff₀ hS]
  have hb' : 1 ≤ S * ((p : ℝ)⁻¹ * ∑ i, s i / (h - s i) ^ 2) := by
    rw [← mul_assoc, mul_comm S, mul_assoc, ← div_eq_inv_mul, le_div_iff₀ hp']
    simpa using hb
  nlinarith [sq_nonneg h]

end AnisotropicLocalLaws
