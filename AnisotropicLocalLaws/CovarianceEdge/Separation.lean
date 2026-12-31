import AnisotropicLocalLaws.CovarianceEdge.CriticalAlgebra

/-! # Separation of covariance critical values

`ky_critical_separation` bounds the difference of two admissible critical values
from below using their parameter separation and an upper bound on pole distances.
The bound does not require either critical point to have nonzero curvature.
-/

open scoped BigOperators

namespace AnisotropicLocalLaws

variable {ι : Type*} [Fintype ι] {p : ℕ} {s : ι → ℝ} {h g R δ : ℝ}

/-- Critical parameters separated by `δ` have values separated by at least
`δ³/(2R²)` if every pole is within distance `R` of the second parameter. -/
theorem ky_critical_separation (hp : 0 < p) (hR : 0 < R) (hδ : 0 < δ)
    (hs : ∀ i, h - s i ≠ 0) (gs : ∀ i, g - s i ≠ 0)
    (hc : kyD p s h = 0) (gc : kyD p s g = 0)
    (hgap : δ ≤ |h - g|) (hup : ∀ i, |g - s i| ≤ R) :
    δ ^ 3 / (2 * R ^ 2) ≤ |kyX p s h - kyX p s g| := by
  have hp' : (0 : ℝ) < p := by positivity
  have hsum := ky_critical_sum hp hc
  have hterm (i : ι) :
      (h - g) ^ 2 * (s i ^ 2 / (h - s i) ^ 2) ≤
        R ^ 2 * (s i / (h - s i) - s i / (g - s i)) ^ 2 := by
    have he : (s i / (h - s i) - s i / (g - s i)) * (g - s i) =
        (g - h) * s i / (h - s i) := by
      field_simp [hs i, gs i]
      ring
    have he2 := congrArg (fun t : ℝ => t ^ 2) he
    have hu : (g - s i) ^ 2 ≤ R ^ 2 := by
      have he := pow_le_pow_left₀ (abs_nonneg _) (hup i) 2
      simpa only [sq_abs] using he
    calc
      _ = (s i / (h - s i) - s i / (g - s i)) ^ 2 * (g - s i) ^ 2 := by
        rw [mul_pow, div_pow, mul_pow] at he2
        rw [show (g - h) ^ 2 = (h - g) ^ 2 by ring] at he2
        calc
          _ = (h - g) ^ 2 * s i ^ 2 / (h - s i) ^ 2 := by ring
          _ = _ := he2.symm
      _ ≤ (s i / (h - s i) - s i / (g - s i)) ^ 2 * R ^ 2 :=
        mul_le_mul_of_nonneg_left hu (sq_nonneg _)
      _ = _ := mul_comm _ _
  have hb := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hterm i)
  rw [← Finset.mul_sum, ← Finset.mul_sum, hsum] at hb
  have hnorm : (h - g) ^ 2 / R ^ 2 ≤ (p : ℝ)⁻¹ *
      ∑ i, (s i / (h - s i) - s i / (g - s i)) ^ 2 := by
    rw [div_le_iff₀ (sq_pos_of_pos hR)]
    have he : (p : ℝ) * ((p : ℝ)⁻¹ *
        (∑ i, (s i / (h - s i) - s i / (g - s i)) ^ 2) * R ^ 2) =
        R ^ 2 * ∑ i, (s i / (h - s i) - s i / (g - s i)) ^ 2 := by
      field_simp
    apply le_of_mul_le_mul_left (a := (p : ℝ)) _ hp'
    rw [he]
    nlinarith
  rw [ky_critical_difference hp hs gs hc gc, abs_mul, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (p : ℝ)⁻¹),
    abs_of_nonneg (by positivity : 0 ≤ ∑ i, (s i / (h - s i) - s i / (g - s i)) ^ 2),
    abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hg : δ ^ 3 ≤ |h - g| ^ 3 := pow_le_pow_left₀ hδ.le hgap 3
  calc
    _ ≤ |h - g| ^ 3 / (2 * R ^ 2) := div_le_div_of_nonneg_right hg (by positivity)
    _ = |h - g| / 2 * ((h - g) ^ 2 / R ^ 2) := by rw [← sq_abs (h - g)]; ring
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hnorm (by positivity : 0 ≤ |h - g| / 2)]

end AnisotropicLocalLaws
