import AnisotropicLocalLaws.Dyson.Perturbation

/-! # Imaginary-part bounds and continuity of the scalar solution

`im_h_eq` relates the imaginary parts of the transformed parameter and scalar solution.
`im_h_mul_norm_sq_le` bounds Im h |m|² by (p/n) Im m.
`mdet_sub_eq` factors a difference of scalar solutions through two trace kernels.
`mdet_lip` bounds this difference by the parameter distance and inverse imaginary parts.
-/

open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ} {z z' : ℂ}

omit [DecidableEq n] in
/-- `|n⁻¹ Tr XY| ≤ (n⁻¹Σ|X_{ij}|² · n⁻¹Σ|Y_{ij}|²)^{1/2}`. -/
theorem norm_ninv_trace_mul_le {ι : Type*} [Fintype ι] (X Y : Matrix ι ι ℂ) :
    ‖ninv n * Matrix.trace (X * Y)‖ ≤
      √(((Fintype.card n : ℝ)⁻¹ * hs2 X) * ((Fintype.card n : ℝ)⁻¹ * hs2 Y)) := by
  have hc : 0 ≤ (Fintype.card n : ℝ)⁻¹ := by positivity
  rw [norm_mul, ninv_eq_real, Complex.norm_real, Real.norm_of_nonneg hc]
  have e : ((Fintype.card n : ℝ)⁻¹ * hs2 X) * ((Fintype.card n : ℝ)⁻¹ * hs2 Y) =
      (Fintype.card n : ℝ)⁻¹ ^ 2 * (hs2 X * hs2 Y) := by ring
  rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]
  exact mul_le_mul_of_nonneg_left (norm_trace_mul_le_hs X Y) hc

/-- `|Tr X|² ≤ |ι| Σ|X_{ij}|²`. -/
theorem norm_trace_sq_le_card {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) :
    ‖Matrix.trace X‖ ^ 2 ≤ (Fintype.card ι : ℝ) * hs2 X := by
  have h1 : hs2 (1 : Matrix ι ι ℂ) = Fintype.card ι := by
    simp only [hs2, Matrix.one_apply]
    simp [apply_ite]
  have h := norm_trace_mul_le_hs X (1 : Matrix ι ι ℂ)
  rw [mul_one, h1] at h
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [Real.sq_sqrt (mul_nonneg (hs2_nonneg _) (Nat.cast_nonneg _))] at h2
  linarith

/-- `Im h = η + β Im m`, with `β = n⁻¹ Σ|(AR)_{ij}|²`. -/
theorem im_h_eq (hA : Aᵀ = A) {w m : ℂ} (hm : 0 < m.im) :
    (w - phi A m).im = w.im + betaOf A m * m.im := by
  rw [Complex.sub_im, phi, ninv_eq_real, Complex.im_ofReal_mul,
    im_trace_ARof hA (isUnit_one_add_smul hA hm), betaOf]
  ring

variable [Nonempty p] [Nonempty n]

/-- **`Im h(z) |m(z)|² ≤ y Im m(z)`**, `y = p/n`. With `Im h ≥ η` this contains
`η|m|² ≤ y Im m`. -/
theorem im_h_mul_norm_sq_le (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) :
    (z - phi A (mdet B A z)).im * ‖mdet B A z‖ ^ 2 ≤
      (Fintype.card p : ℝ) / Fintype.card n * (mdet B A z).im := by
  have hs := mdet_spec hB hA hz
  have hh := im_sub_phi_pos hA hz hs.1
  have h1 := im_m_eq hB hA hz hs
  have h2 := norm_trace_sq_le_card (Mof B z (phi A (mdet B A z)))
  have h3 : ‖mdet B A z‖ ^ 2 =
      (Fintype.card n : ℝ)⁻¹ ^ 2 * ‖Matrix.trace (Mof B z (phi A (mdet B A z)))‖ ^ 2 := by
    conv_lhs => rw [hs.2, norm_mul, ninv_eq_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), mul_pow]
  calc _ ≤ (z - phi A (mdet B A z)).im * ((Fintype.card n : ℝ)⁻¹ ^ 2 *
        ((Fintype.card p : ℝ) * hs2 (Mof B z (phi A (mdet B A z))))) := by rw [h3]; gcongr
    _ = (Fintype.card p : ℝ) / Fintype.card n * ((z - phi A (mdet B A z)).im *
        ((Fintype.card n : ℝ)⁻¹ * hs2 (Mof B z (phi A (mdet B A z))))) := by
      rw [div_eq_mul_inv]; ring
    _ = _ := by rw [← h1]

/-- `n⁻¹Σ|M_{ij}|² ≤ y/(Im h)²`. -/
theorem alphaOf_mdet_le (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) :
    alphaOf B A z (mdet B A z) ≤
      (Fintype.card p : ℝ) / Fintype.card n / (z - phi A (mdet B A z)).im ^ 2 := by
  have hs := mdet_spec hB hA hz
  have hh := im_sub_phi_pos hA hz hs.1
  have h1 : (mdet B A z).im = (z - phi A (mdet B A z)).im * alphaOf B A z (mdet B A z) :=
    im_m_eq hB hA hz hs
  have h2 := (Complex.im_le_norm _).trans (norm_mdet_le_div hB hA hz)
  rw [h1, le_div_iff₀ hh] at h2
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- The difference of `m` at two points: `(1 - S S₂)(m - m') = (z - z') S` with
`S = n⁻¹ Tr M(z)M(z')`, `S₂ = n⁻¹ Tr A R(z') A R(z)`. -/
theorem mdet_sub_eq (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (hz' : 0 < z'.im) :
    (1 - ninv n * Matrix.trace (Mof B z (phi A (mdet B A z)) * Mof B z' (phi A (mdet B A z'))) *
        Sfac2 A (mdet B A z') (mdet B A z)) * (mdet B A z - mdet B A z') =
      (z - z') * (ninv n *
        Matrix.trace (Mof B z (phi A (mdet B A z)) * Mof B z' (phi A (mdet B A z')))) := by
  have hs := mdet_spec hB hA hz
  have hs' := mdet_spec hB hA hz'
  set m := mdet B A z
  set m' := mdet B A z'
  have hφ := phi_sub (isUnit_one_add_smul hA hs'.1) (isUnit_one_add_smul hA hs.1)
  have e0 : phi A m' - z' = phi A m' - z' + z - z := by ring
  have e : Mof B z' (phi A m') = Mof B z (phi A m' - z' + z) := by rw [Mof, Mof, ← e0]
  have hu' : IsUnit (cx B + (phi A m' - z' + z - z) • (1 : Matrix p p ℂ)) := by
    rw [← e0]; exact isUnit_Mof_of_im hB hA hz' hs'.1
  have hM := Mof_sub (isUnit_Mof_of_im hB hA hz hs.1) hu'
  rw [← e] at hM
  have h1 : m - m' = (phi A m' - z' + z - phi A m) *
      (ninv n * Matrix.trace (Mof B z (phi A m) * Mof B z' (phi A m'))) := by
    conv_lhs => rw [hs.2, hs'.2]
    rw [← mul_sub, ← Matrix.trace_sub, hM, Matrix.trace_smul, smul_eq_mul]
    ring
  linear_combination h1 +
    (ninv n * Matrix.trace (Mof B z (phi A m) * Mof B z' (phi A m'))) * hφ

/-- **`m` is Lipschitz away from the real axis:** `|m(z) - m(z')| ≤ y |z - z'|/(Im z Im z')`,
`y = p/n`, for all `z`, `z'` in the upper half plane. -/
theorem mdet_lip (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (hz' : 0 < z'.im) :
    ‖mdet B A z - mdet B A z'‖ ≤
      (Fintype.card p : ℝ) / Fintype.card n * (‖z - z'‖ * (z.im⁻¹ * z'.im⁻¹)) := by
  have hs := mdet_spec hB hA hz
  have hs' := mdet_spec hB hA hz'
  have key := mdet_sub_eq hB hA hz hz'
  have hα := alphaOf_mdet_le hB hA hz
  have hα' := alphaOf_mdet_le hB hA hz'
  have hH := im_h_ge hB hA hz
  have hH' := im_h_ge hB hA hz'
  have hb := im_h_eq hA (w := z) hs.1
  have hb' := im_h_eq hA (w := z') hs'.1
  have ha : (mdet B A z).im = (z - phi A (mdet B A z)).im * alphaOf B A z (mdet B A z) :=
    im_m_eq hB hA hz hs
  have ha' : (mdet B A z').im = (z' - phi A (mdet B A z')).im * alphaOf B A z' (mdet B A z') :=
    im_m_eq hB hA hz' hs'
  have hα0 := alphaOf_nonneg B A z (mdet B A z)
  have hα0' := alphaOf_nonneg B A z' (mdet B A z')
  have hβ0 := betaOf_nonneg A (mdet B A z)
  have hβ0' := betaOf_nonneg A (mdet B A z')
  have hS := norm_ninv_trace_mul_le (n := n) (Mof B z (phi A (mdet B A z)))
    (Mof B z' (phi A (mdet B A z')))
  have hS2 : ‖Sfac2 A (mdet B A z') (mdet B A z)‖ ≤
      √(betaOf A (mdet B A z') * betaOf A (mdet B A z)) := by
    have h := norm_ninv_trace_mul_le (n := n) (cx A * Rof A (mdet B A z'))
      (cx A * Rof A (mdet B A z))
    rwa [← mul_assoc] at h
  change _ ≤ √(alphaOf B A z (mdet B A z) * alphaOf B A z' (mdet B A z')) at hS
  set S := ninv n * Matrix.trace (Mof B z (phi A (mdet B A z)) * Mof B z' (phi A (mdet B A z')))
  set S₂ := Sfac2 A (mdet B A z') (mdet B A z)
  set H := (z - phi A (mdet B A z)).im
  set H' := (z' - phi A (mdet B A z')).im
  set α := alphaOf B A z (mdet B A z)
  set α' := alphaOf B A z' (mdet B A z')
  set β := betaOf A (mdet B A z)
  set β' := betaOf A (mdet B A z')
  set y : ℝ := (Fintype.card p : ℝ) / Fintype.card n
  have hy : 0 ≤ y := by positivity
  have hHp : 0 < H := by linarith
  have hHp' : 0 < H' := by linarith
  -- `1 - αβ = η/H`
  have e1 : 1 - α * β = z.im / H := by
    rw [eq_div_iff hHp.ne']; rw [ha] at hb; linear_combination hb
  have e1' : 1 - α' * β' = z'.im / H' := by
    rw [eq_div_iff hHp'.ne']; rw [ha'] at hb'; linear_combination hb'
  have hP : ‖S * S₂‖ ≤ (α * β + α' * β') / 2 := by
    rw [norm_mul]
    calc ‖S‖ * ‖S₂‖ ≤ √(α * α') * √(β' * β) :=
          mul_le_mul hS hS2 (norm_nonneg _) (Real.sqrt_nonneg _)
      _ = √((α * β) * (α' * β')) := by
          rw [← Real.sqrt_mul (mul_nonneg hα0 hα0')]; congr 1; ring
      _ ≤ _ := sqrt_mul_le_avg (mul_nonneg hα0 hβ0) (mul_nonneg hα0' hβ0')
  have hSy : ‖S‖ ≤ y / (H * H') := by
    refine hS.trans (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
    calc α * α' ≤ y / H ^ 2 * (y / H' ^ 2) := mul_le_mul hα hα' hα0' (by positivity)
      _ = _ := by field_simp
  have hlow : (z.im / H + z'.im / H') / 2 ≤ ‖1 - S * S₂‖ := by
    have := norm_sub_norm_le (1 : ℂ) (S * S₂)
    rw [norm_one] at this
    linarith
  have h1 : (z.im / H + z'.im / H') / 2 * ‖mdet B A z - mdet B A z'‖ ≤
      ‖z - z'‖ * (y / (H * H')) := by
    calc _ ≤ ‖1 - S * S₂‖ * ‖mdet B A z - mdet B A z'‖ := by gcongr
      _ = ‖z - z'‖ * ‖S‖ := by rw [← norm_mul, key, norm_mul]
      _ ≤ _ := by gcongr
  have h2 : (z.im * z'.im) / (H * H') ≤ (z.im / H + z'.im / H') / 2 := by
    have k1 : (z.im * z'.im) / (H * H') ≤ z.im / H := by
      rw [mul_div_mul_comm]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one hHp').mpr hH')
    have k2 : (z.im * z'.im) / (H * H') ≤ z'.im / H' := by
      rw [mul_div_mul_comm]
      exact mul_le_of_le_one_left (by positivity) ((div_le_one hHp).mpr hH)
    linarith
  have h3 : (z.im * z'.im) / (H * H') * ‖mdet B A z - mdet B A z'‖ ≤
      ‖z - z'‖ * (y / (H * H')) := (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans h1
  have h4 : z.im * z'.im * ‖mdet B A z - mdet B A z'‖ ≤ ‖z - z'‖ * y := by
    have h5 := mul_le_mul_of_nonneg_right h3 (mul_pos hHp hHp').le
    have k1 : (z.im * z'.im) / (H * H') * ‖mdet B A z - mdet B A z'‖ * (H * H') =
        z.im * z'.im * ‖mdet B A z - mdet B A z'‖ := by field_simp
    have k2 : ‖z - z'‖ * (y / (H * H')) * (H * H') = ‖z - z'‖ * y := by field_simp
    rwa [k1, k2] at h5
  calc ‖mdet B A z - mdet B A z'‖
      = (z.im * z'.im)⁻¹ * (z.im * z'.im * ‖mdet B A z - mdet B A z'‖) := by field_simp
    _ ≤ (z.im * z'.im)⁻¹ * (‖z - z'‖ * y) := by gcongr
    _ = _ := by rw [mul_inv]; ring

end AnisotropicLocalLaws
