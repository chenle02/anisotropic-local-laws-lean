import AnisotropicLocalLaws.Fluctuation.AveragedSites

/-! # Scalar counting for averaged fluctuations

`AvP` records the size, support, resolvent, and comparison parameters.
`AvP.gen` bounds allocations of total derivative order at least three.
`AvP.c20` and the other order-two cases give the sharper low-order bounds.
`AvP.second` controls the second-cumulant contribution by the fourth power of the scale.
-/

namespace AnisotropicLocalLaws

/-- The parameters at one `n` and one spectral parameter. -/
structure AvP (N h x r a K : ℝ) : Prop where
  h_pos : 0 < h
  N_eq : N = (h ^ 2)⁻¹
  h_le : h ≤ x
  x_le : x ≤ 1
  r_nonneg : 0 ≤ r
  r_le : r ≤ 1
  a_ge : 1 ≤ a
  ax : a * x ≤ 1
  ninv : N⁻¹ ≤ K * r ^ 2
  K_ge : 1 ≤ K

variable {N h x r a K : ℝ}

theorem AvP.x_nonneg (P : AvP N h x r a K) : 0 ≤ x := P.h_pos.le.trans P.h_le

theorem AvP.s_nonneg (P : AvP N h x r a K) : 0 ≤ x + r := add_nonneg P.x_nonneg P.r_nonneg

theorem AvP.s_le (P : AvP N h x r a K) : x + r ≤ 2 := by linarith [P.x_le, P.r_le]

theorem AvP.a_pos (P : AvP N h x r a K) : 0 < a := lt_of_lt_of_le one_pos P.a_ge

/-- `a^p ≤ a^q` for `p ≤ q`. -/
theorem AvP.apow (P : AvP N h x r a K) {p q : ℕ} (hpq : p ≤ q) : a ^ p ≤ a ^ q :=
  pow_le_pow_right₀ P.a_ge hpq

/-- `s^{q+1} ≤ 2 s^q`. -/
theorem AvP.spow (P : AvP N h x r a K) (q : ℕ) : (x + r) ^ (q + 1) ≤ 2 * (x + r) ^ q := by
  rw [pow_succ]
  have := pow_nonneg P.s_nonneg q
  nlinarith [P.s_le]

theorem AvP.h_le_s (P : AvP N h x r a K) : h ≤ x + r := by linarith [P.h_le, P.r_nonneg]

theorem AvP.r_le_s (P : AvP N h x r a K) : r ≤ x + r := by linarith [P.x_nonneg]

theorem AvP.x_le_s (P : AvP N h x r a K) : x ≤ x + r := by linarith [P.r_nonneg]

theorem AvP.a_le_pow (P : AvP N h x r a K) {q : ℕ} (hq : 1 ≤ q) : a ≤ a ^ q := by
  calc a = a ^ 1 := (pow_one a).symm
    _ ≤ a ^ q := P.apow hq

theorem le_mul3 {x1 x2 x3 y1 y2 y3 : ℝ} (h1 : x1 ≤ y1) (h2 : x2 ≤ y2) (h3 : x3 ≤ y3)
    (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3) : x1 * x2 * x3 ≤ y1 * y2 * y3 := by
  have hy1 := hx1.trans h1
  have hy2 := hx2.trans h2
  exact mul_le_mul (mul_le_mul h1 h2 hx2 hy1) h3 hx3 (mul_nonneg hy1 hy2)

theorem AvP.hpow (P : AvP N h x r a K) (m : ℕ) : h ^ m ≤ (x + r) ^ m :=
  pow_le_pow_left₀ P.h_pos.le P.h_le_s m

theorem AvP.rpow (P : AvP N h x r a K) (m : ℕ) : r ^ m ≤ (x + r) ^ m :=
  pow_le_pow_left₀ P.r_nonneg P.r_le_s m

/-- `a^p s^{q+1} ≤ 2 a^p s^q`. -/
theorem AvP.drop (P : AvP N h x r a K) (p q : ℕ) :
    a ^ p * (x + r) ^ (q + 1) ≤ 2 * (a ^ p * (x + r) ^ q) := by
  have := mul_le_mul_of_nonneg_left (P.spow q) (pow_nonneg P.a_pos.le p)
  linarith

theorem psi_pow_eq (a s : ℝ) (w : ℕ) :
    ((a ^ 3 * s) ^ 2) ^ (w + 1) = a ^ (6 * (w + 1)) * (s ^ 2 * s ^ (2 * w)) := by
  rw [← pow_mul, mul_pow, ← pow_mul, show 3 * (2 * (w + 1)) = 6 * (w + 1) by ring,
    show 2 * (w + 1) = 2 + 2 * w by ring, pow_add]

/-- **`k ≥ 3`**: `h³ x^{k-2} (a^{k-w} (Cβ a r²)^w (2K a N)) ≤ Cβ^w 2K ψ^{w+1}`. -/
theorem AvP.gen (P : AvP N h x r a K) {k w : ℕ} (hk : 3 ≤ k) (hw : w ≤ k) {Cb : ℝ} (hCb : 0 ≤ Cb) :
    h ^ 3 * x ^ (k - 2) * (a ^ (k - w) * (Cb * a * r ^ 2) ^ w * (2 * K * a * N)) ≤
      Cb ^ w * (2 * K) * ((a ^ 3 * (x + r)) ^ 2) ^ (w + 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  have hh := P.h_pos
  have hx := P.x_nonneg
  have ha := P.a_pos
  have hr := P.r_nonneg
  have hK : 0 ≤ K := by linarith [P.K_ge]
  have e1 : h ^ 3 * x ^ (j + 3 - 2) * (a ^ (j + 3 - w) * (Cb * a * r ^ 2) ^ w * (2 * K * a * N)) =
      Cb ^ w * (2 * K) * (h * x ^ (j + 1) * (a ^ (j + 3 - w) * a ^ w) * a * r ^ (2 * w)) := by
    rw [P.N_eq, show j + 3 - 2 = j + 1 by omega, mul_pow, mul_pow, ← pow_mul, mul_comm 2 w]
    field_simp
  rw [e1, pow_sub_mul_pow a hw, psi_pow_eq]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hax : (a * x) ^ j ≤ 1 := pow_le_one₀ (by positivity) P.ax
  have hhx := P.h_le
  calc h * x ^ (j + 1) * a ^ (j + 3) * a * r ^ (2 * w)
      ≤ x * x ^ (j + 1) * a ^ (j + 3) * a * r ^ (2 * w) := by gcongr
    _ = (a * x) ^ j * (a ^ 4 * x ^ 2) * r ^ (2 * w) := by ring
    _ ≤ 1 * (a ^ 4 * x ^ 2) * r ^ (2 * w) := by gcongr
    _ = a ^ 4 * (x ^ 2 * r ^ (2 * w)) := by ring
    _ ≤ a ^ (6 * (w + 1)) * ((x + r) ^ 2 * (x + r) ^ (2 * w)) :=
        mul_le_mul (P.apow (by omega)) (mul_le_mul (pow_le_pow_left₀ hx P.x_le_s 2) (P.rpow _)
          (by positivity) (by positivity)) (by positivity) (by positivity)

/-- **`(r, w) = (0, 2)`**, with `γ₀`. -/
theorem AvP.c02 (P : AvP N h x r a K) {Cb cm : ℝ} (hCb : 0 ≤ Cb) (hcm : 0 ≤ cm) :
    h ^ 3 * x ^ (2 - 2) * ((Cb * a * r ^ 2) ^ (2 - 1) *
      (N⁻¹ ^ 2 * 2 * (2 * ((K + 2) * N) * (N * r ^ 2)) +
        N⁻¹ * ((a ^ 4 * (x + r) ^ 3 + a ^ 4 * (x + r) ^ 3) * (cm * N ^ 2 * r)))) ≤
      (8 * (K + 2) * Cb + 4 * cm * Cb) * ((a ^ 3 * (x + r)) ^ 2) ^ (2 + 1) := by
  have hh := P.h_pos
  have ha := P.a_pos
  have hr := P.r_nonneg
  have hs := P.s_nonneg
  have hK : 0 ≤ K := by linarith [P.K_ge]
  have e : h ^ 3 * x ^ (2 - 2) * ((Cb * a * r ^ 2) ^ (2 - 1) *
      (N⁻¹ ^ 2 * 2 * (2 * ((K + 2) * N) * (N * r ^ 2)) +
        N⁻¹ * ((a ^ 4 * (x + r) ^ 3 + a ^ 4 * (x + r) ^ 3) * (cm * N ^ 2 * r)))) =
      4 * (K + 2) * Cb * (h ^ 3 * a * r ^ 4) + 2 * cm * Cb * (h * a ^ 5 * r ^ 3 * (x + r) ^ 3) := by
    rw [P.N_eq]
    norm_num
    field_simp
    ring
  rw [e]
  have t1 : h ^ 3 * a * r ^ 4 ≤ 2 * (a ^ 18 * (x + r) ^ 6) := by
    calc h ^ 3 * a * r ^ 4 ≤ (x + r) ^ 3 * a ^ 18 * (x + r) ^ 4 :=
          le_mul3 (P.hpow 3) (P.a_le_pow (by norm_num)) (P.rpow 4) (by positivity) ha.le
            (by positivity)
      _ = a ^ 18 * (x + r) ^ (6 + 1) := by ring
      _ ≤ _ := P.drop 18 6
  have t2 : h * a ^ 5 * r ^ 3 * (x + r) ^ 3 ≤ 2 * (a ^ 18 * (x + r) ^ 6) := by
    calc h * a ^ 5 * r ^ 3 * (x + r) ^ 3 ≤ (x + r) * a ^ 18 * (x + r) ^ 3 * (x + r) ^ 3 :=
          mul_le_mul_of_nonneg_right (le_mul3 P.h_le_s (P.apow (by norm_num)) (P.rpow 3)
            hh.le (by positivity) (by positivity)) (by positivity)
      _ = a ^ 18 * (x + r) ^ (6 + 1) := by ring
      _ ≤ _ := P.drop 18 6
  have e2 : ((a ^ 3 * (x + r)) ^ 2) ^ (2 + 1) = a ^ 18 * (x + r) ^ 6 := by ring
  rw [e2]
  have c1 : 0 ≤ 4 * (K + 2) * Cb := by positivity
  have c2 : 0 ≤ 2 * cm * Cb := by positivity
  nlinarith [mul_le_mul_of_nonneg_left t1 c1, mul_le_mul_of_nonneg_left t2 c2]

/-- **`(r, w) = (1, 1)`**, with `γ₁`. -/
theorem AvP.c11 (P : AvP N h x r a K) {cm : ℝ} (hcm : 0 ≤ cm) :
    h ^ 3 * x ^ (2 - 2) * ((1 : ℝ) * (N⁻¹ * (2 * a ^ (1 + 1)) *
      (N⁻¹ * (cm * N ^ 2 * r) + K * N ^ 2 * (a ^ 4 * (x + r) ^ 3 + a ^ 4 * (x + r) ^ 3)))) ≤
      (2 * cm + 4 * K) * ((a ^ 3 * (x + r)) ^ 2) ^ (1 + 1) := by
  have hh := P.h_pos
  have ha := P.a_pos
  have hr := P.r_nonneg
  have hs := P.s_nonneg
  have hK : 0 ≤ K := by linarith [P.K_ge]
  have e : h ^ 3 * x ^ (2 - 2) * ((1 : ℝ) * (N⁻¹ * (2 * a ^ (1 + 1)) *
      (N⁻¹ * (cm * N ^ 2 * r) + K * N ^ 2 * (a ^ 4 * (x + r) ^ 3 + a ^ 4 * (x + r) ^ 3)))) =
      2 * cm * (h ^ 3 * a ^ 2 * r) + 4 * K * (h * a ^ 6 * (x + r) ^ 3) := by
    rw [P.N_eq]
    norm_num
    field_simp
    ring
  rw [e]
  have t1 : h ^ 3 * a ^ 2 * r ≤ a ^ 12 * (x + r) ^ 4 := by
    calc h ^ 3 * a ^ 2 * r ≤ (x + r) ^ 3 * a ^ 12 * (x + r) :=
          le_mul3 (P.hpow 3) (P.apow (by norm_num)) P.r_le_s (by positivity) (by positivity) hr
      _ = _ := by ring
  have t2 : h * a ^ 6 * (x + r) ^ 3 ≤ a ^ 12 * (x + r) ^ 4 := by
    calc h * a ^ 6 * (x + r) ^ 3 ≤ (x + r) * a ^ 12 * (x + r) ^ 3 :=
          le_mul3 P.h_le_s (P.apow (by norm_num)) le_rfl hh.le (by positivity) (by positivity)
      _ = _ := by ring
  have e2 : ((a ^ 3 * (x + r)) ^ 2) ^ (1 + 1) = a ^ 12 * (x + r) ^ 4 := by ring
  rw [e2]
  nlinarith [mul_le_mul_of_nonneg_left t1 (by positivity : (0 : ℝ) ≤ 2 * cm),
    mul_le_mul_of_nonneg_left t2 (by positivity : (0 : ℝ) ≤ 4 * K)]

/-- **`(r, w) = (0, 1)`**, with `γ₂`. -/
theorem AvP.c01 (P : AvP N h x r a K) {Cb cm : ℝ} (hCb : 0 ≤ Cb) (hcm : 0 ≤ cm) :
    h ^ 3 * x ^ (2 - 2) * ((1 : ℝ) * (a ^ (2 - 1) * (Cb * a * r ^ 2) * (N⁻¹ * (cm * N ^ 2 * r)))) ≤
      (Cb * cm) * ((a ^ 3 * (x + r)) ^ 2) ^ (1 + 1) := by
  have hh := P.h_pos
  have ha := P.a_pos
  have hr := P.r_nonneg
  have hs := P.s_nonneg
  have e : h ^ 3 * x ^ (2 - 2) * ((1 : ℝ) * (a ^ (2 - 1) * (Cb * a * r ^ 2) *
      (N⁻¹ * (cm * N ^ 2 * r)))) = Cb * cm * (h * a ^ 2 * r ^ 3) := by
    rw [P.N_eq]
    norm_num
    field_simp
  rw [e]
  have t : h * a ^ 2 * r ^ 3 ≤ a ^ 12 * (x + r) ^ 4 := by
    calc h * a ^ 2 * r ^ 3 ≤ (x + r) * a ^ 12 * (x + r) ^ 3 :=
          le_mul3 P.h_le_s (P.apow (by norm_num)) (P.rpow 3) hh.le (by positivity) (by positivity)
      _ = _ := by ring
  have e2 : ((a ^ 3 * (x + r)) ^ 2) ^ (1 + 1) = a ^ 12 * (x + r) ^ 4 := by ring
  rw [e2]
  exact mul_le_mul_of_nonneg_left t (by positivity)

/-- **`(r, w) = (2, 0)`**, with the parity bound. -/
theorem AvP.c20 (P : AvP N h x r a K) {cm : ℝ} (hcm : 0 ≤ cm) :
    h ^ 3 * x ^ (2 - 2) * ((1 : ℝ) * (N⁻¹ * ((16 * (a + a) ^ 2) *
      (cm * N ^ 2 * r + cm * N ^ 2 * r)))) ≤ (128 * cm) * ((a ^ 3 * (x + r)) ^ 2) ^ (0 + 1) := by
  have hh := P.h_pos
  have ha := P.a_pos
  have hr := P.r_nonneg
  have hs := P.s_nonneg
  have e : h ^ 3 * x ^ (2 - 2) * ((1 : ℝ) * (N⁻¹ * ((16 * (a + a) ^ 2) *
      (cm * N ^ 2 * r + cm * N ^ 2 * r)))) = 128 * cm * (h * a ^ 2 * r) := by
    rw [P.N_eq]
    norm_num
    field_simp
    ring
  rw [e]
  have t : h * a ^ 2 * r ≤ a ^ 6 * (x + r) ^ 2 := by
    calc h * a ^ 2 * r ≤ (x + r) * a ^ 6 * (x + r) :=
          le_mul3 P.h_le_s (P.apow (by norm_num)) P.r_le_s hh.le (by positivity) hr
      _ = _ := by ring
  have e2 : ((a ^ 3 * (x + r)) ^ 2) ^ (0 + 1) = a ^ 6 * (x + r) ^ 2 := by ring
  rw [e2]
  exact mul_le_mul_of_nonneg_left t (by positivity)

/-- **The second-cumulant term**: `n⁻¹ γ₀ ≤ C Φ⁴`. -/
theorem AvP.second (P : AvP N h x r a K) {cm : ℝ} (hcm : 0 ≤ cm) :
    N⁻¹ * (N⁻¹ ^ 2 * 2 * (2 * ((K + 2) * N) * (N * r ^ 2)) +
      N⁻¹ * ((a ^ 4 * (x + r) ^ 3 + a ^ 4 * (x + r) ^ 3) * (cm * N ^ 2 * r))) ≤
      (4 * (K + 2) * K + 2 * cm) * ((a ^ 3 * (x + r)) ^ 2) ^ 2 := by
  have hh := P.h_pos
  have ha := P.a_pos
  have hr := P.r_nonneg
  have hs := P.s_nonneg
  have hK : 0 ≤ K := by linarith [P.K_ge]
  have hN0 : 0 < N := by rw [P.N_eq]; positivity
  have e : N⁻¹ * (N⁻¹ ^ 2 * 2 * (2 * ((K + 2) * N) * (N * r ^ 2)) +
      N⁻¹ * ((a ^ 4 * (x + r) ^ 3 + a ^ 4 * (x + r) ^ 3) * (cm * N ^ 2 * r))) =
      4 * (K + 2) * (N⁻¹ * r ^ 2) + 2 * cm * (a ^ 4 * r * (x + r) ^ 3) := by
    field_simp
    ring
  rw [e]
  have t1 : N⁻¹ * r ^ 2 ≤ K * (a ^ 12 * (x + r) ^ 4) := by
    calc N⁻¹ * r ^ 2 ≤ (K * r ^ 2) * r ^ 2 := mul_le_mul_of_nonneg_right P.ninv (by positivity)
      _ = K * (1 * r ^ 4) := by ring
      _ ≤ K * (a ^ 12 * (x + r) ^ 4) := mul_le_mul_of_nonneg_left
          (mul_le_mul (one_le_pow₀ P.a_ge) (P.rpow 4) (by positivity) (by positivity)) hK
  have t2 : a ^ 4 * r * (x + r) ^ 3 ≤ a ^ 12 * (x + r) ^ 4 := by
    calc a ^ 4 * r * (x + r) ^ 3 ≤ a ^ 12 * (x + r) * (x + r) ^ 3 :=
          le_mul3 (P.apow (by norm_num)) P.r_le_s le_rfl (by positivity) hr (by positivity)
      _ = _ := by ring
  have e2 : ((a ^ 3 * (x + r)) ^ 2) ^ 2 = a ^ 12 * (x + r) ^ 4 := by ring
  rw [e2]
  nlinarith [mul_le_mul_of_nonneg_left t1 (by positivity : (0 : ℝ) ≤ 4 * (K + 2)),
    mul_le_mul_of_nonneg_left t2 (by positivity : (0 : ℝ) ≤ 2 * cm)]

end AnisotropicLocalLaws
