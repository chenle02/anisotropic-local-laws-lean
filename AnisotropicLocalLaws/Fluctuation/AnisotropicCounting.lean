import AnisotropicLocalLaws.Fluctuation.AnisotropicGamma

/-! # Scalar counting for anisotropic fluctuations

`AvP.an_gen` bounds the weights of allocations with at most `k - 2` active factors.
`AvP.an_c0`, `AvP.an_c1`, and `AvP.an_c2` handle the three extremal allocations.
All bounds use powers of the anisotropic comparison scale `a³ (x + r)`.
-/

namespace AnisotropicLocalLaws

variable {N h x r a K q : ℝ}

theorem AvP.hN (P : AvP N h x r a K) : h ^ 2 * N = 1 := by
  rw [P.N_eq]; exact mul_inv_cancel₀ (pow_ne_zero 2 P.h_pos.ne')

theorem le_mul4 {x1 x2 x3 x4 y1 y2 y3 y4 : ℝ} (h1 : x1 ≤ y1) (h2 : x2 ≤ y2) (h3 : x3 ≤ y3)
    (h4 : x4 ≤ y4) (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3) (hx4 : 0 ≤ x4) :
    x1 * x2 * x3 * x4 ≤ y1 * y2 * y3 * y4 :=
  mul_le_mul (le_mul3 h1 h2 h3 hx1 hx2 hx3) h4 hx4
    (mul_nonneg (mul_nonneg (hx1.trans h1) (hx2.trans h2)) (hx3.trans h3))

/-- `w ≤ k - 2`: `h³ x^{k-2} a^{k-w} (a³)^w N q r ≤ (a³(x+r))^{w+1}`. -/
theorem AvP.an_gen (P : AvP N h x r a K) (hq : q * h = 1) {k w : ℕ} (hw : w + 2 ≤ k) :
    h ^ 3 * x ^ (k - 2) * (a ^ (k - w) * (a ^ 3) ^ w * (N * (q * r))) ≤
      (a ^ 3 * (x + r)) ^ (w + 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = w + 2 + j := ⟨k - (w + 2), by omega⟩
  have hx := P.x_nonneg
  have ha := P.a_pos.le
  have hr := P.r_nonneg
  have e : h ^ 3 * x ^ (w + 2 + j - 2) * (a ^ (w + 2 + j - w) * (a ^ 3) ^ w * (N * (q * r))) =
      (h ^ 2 * N) * (q * h) * ((a * x) ^ j * a ^ (3 * w + 2) * x ^ w * r) := by
    rw [show w + 2 + j - 2 = w + j by omega, show w + 2 + j - w = 2 + j by omega]
    ring
  rw [e, P.hN, hq, one_mul, one_mul]
  calc (a * x) ^ j * a ^ (3 * w + 2) * x ^ w * r ≤ 1 * a ^ (3 * w + 3) * (x + r) ^ w * (x + r) :=
        le_mul4 (pow_le_one₀ (by positivity) P.ax) (P.apow (by omega))
          (pow_le_pow_left₀ hx P.x_le_s w) P.r_le_s (by positivity) (by positivity)
          (by positivity) hr
    _ = _ := by rw [mul_pow, ← pow_mul]; ring

/-- `(r, w) = (0, k)`, with `γ₀ = a (N r²) (q r)`. -/
theorem AvP.an_c0 (P : AvP N h x r a K) (hq : q * h = 1) {k : ℕ} (hk : 2 ≤ k) :
    h ^ 3 * x ^ (k - 2) * ((a ^ 3) ^ (k - 1) * (a * (N * r ^ 2) * (q * r))) ≤
      (a ^ 3 * (x + r)) ^ (k + 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have hx := P.x_nonneg
  have ha := P.a_pos.le
  have hr := P.r_nonneg
  have e : h ^ 3 * x ^ (j + 2 - 2) * ((a ^ 3) ^ (j + 2 - 1) * (a * (N * r ^ 2) * (q * r))) =
      (h ^ 2 * N) * (q * h) * (1 * a ^ (3 * j + 4) * x ^ j * r ^ 3) := by
    rw [show j + 2 - 2 = j by omega, show j + 2 - 1 = j + 1 by omega]
    ring
  rw [e, P.hN, hq, one_mul, one_mul]
  calc 1 * a ^ (3 * j + 4) * x ^ j * r ^ 3 ≤ 1 * a ^ (3 * j + 9) * (x + r) ^ j * (x + r) ^ 3 :=
        le_mul4 le_rfl (P.apow (by omega)) (pow_le_pow_left₀ hx P.x_le_s j) (P.rpow 3)
          zero_le_one (by positivity) (by positivity) (by positivity)
    _ = _ := by rw [mul_pow, ← pow_mul]; ring

/-- `(r, w) = (1, k-1)`, with `γ₁ = a³ q (N r²)`. -/
theorem AvP.an_c1 (P : AvP N h x r a K) (hq : q * h = 1) {k : ℕ} (hk : 2 ≤ k) :
    h ^ 3 * x ^ (k - 2) * ((a ^ 3) ^ (k - 2) * (a ^ 3 * q * (N * r ^ 2))) ≤
      (a ^ 3 * (x + r)) ^ k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have hx := P.x_nonneg
  have ha := P.a_pos.le
  have hr := P.r_nonneg
  have e : h ^ 3 * x ^ (j + 2 - 2) * ((a ^ 3) ^ (j + 2 - 2) * (a ^ 3 * q * (N * r ^ 2))) =
      (h ^ 2 * N) * (q * h) * (1 * a ^ (3 * j + 3) * x ^ j * r ^ 2) := by
    rw [show j + 2 - 2 = j by omega]
    ring
  rw [e, P.hN, hq, one_mul, one_mul]
  calc 1 * a ^ (3 * j + 3) * x ^ j * r ^ 2 ≤ 1 * a ^ (3 * j + 6) * (x + r) ^ j * (x + r) ^ 2 :=
        le_mul4 le_rfl (P.apow (by omega)) (pow_le_pow_left₀ hx P.x_le_s j) (P.rpow 2)
          zero_le_one (by positivity) (by positivity) (by positivity)
    _ = _ := by rw [mul_pow, ← pow_mul]; ring

/-- `(r, w) = (0, k-1)`, with `γ₂ = a⁴ q (N r²)`. -/
theorem AvP.an_c2 (P : AvP N h x r a K) (hq : q * h = 1) {k : ℕ} (hk : 2 ≤ k) :
    h ^ 3 * x ^ (k - 2) * ((a ^ 3) ^ (k - 2) * (a ^ 4 * q * (N * r ^ 2))) ≤
      (a ^ 3 * (x + r)) ^ k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have hx := P.x_nonneg
  have ha := P.a_pos.le
  have hr := P.r_nonneg
  have e : h ^ 3 * x ^ (j + 2 - 2) * ((a ^ 3) ^ (j + 2 - 2) * (a ^ 4 * q * (N * r ^ 2))) =
      (h ^ 2 * N) * (q * h) * (1 * a ^ (3 * j + 4) * x ^ j * r ^ 2) := by
    rw [show j + 2 - 2 = j by omega]
    ring
  rw [e, P.hN, hq, one_mul, one_mul]
  calc 1 * a ^ (3 * j + 4) * x ^ j * r ^ 2 ≤ 1 * a ^ (3 * j + 6) * (x + r) ^ j * (x + r) ^ 2 :=
        le_mul4 le_rfl (P.apow (by omega)) (pow_le_pow_left₀ hx P.x_le_s j) (P.rpow 2)
          zero_le_one (by positivity) (by positivity) (by positivity)
    _ = _ := by rw [mul_pow, ← pow_mul]; ring

end AnisotropicLocalLaws
