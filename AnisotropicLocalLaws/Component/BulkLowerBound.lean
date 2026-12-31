import AnisotropicLocalLaws.Component.DeterminantBound

/-! # Lower bounds for the stability determinant

`im_sq_mul_beta_le` relates imaginary parts to Hilbert-Schmidt estimates.
`im_mul_im_le_D` bounds Im m · Im h by the modulus of the stability determinant.
`D_lower_bulk` gives a positive explicit lower bound on a regular bulk domain.
-/

open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section Bound
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ}

/-- The Hilbert-Schmidt form of the estimate: if `n⁻¹‖ēM - eM*‖² ≤ 2εα` and
`n⁻¹‖eY - ēY*‖² ≤ 2εβ`, then `(Im m)² β ≤ 2 y α (1 + |m| ‖A‖)² ε β`. -/
theorem im_sq_mul_beta_le (hA : Aᵀ = A) {w m e : ℂ} {ε : ℝ} (he : star e * e = 1)
    (hsol : m = ninv n * Matrix.trace (Mof B w (phi A m))) (hR : IsUnit (1 + m • cx A))
    (hP : (Fintype.card n : ℝ)⁻¹ * hs2 (star e • Mof B w (phi A m) - e • (Mof B w (phi A m))ᴴ) ≤
      2 * ε * alphaOf B A w m)
    (hQ : (Fintype.card n : ℝ)⁻¹ * hs2 (e • (cx A * Rof A m) - star e • (cx A * Rof A m)ᴴ) ≤
      2 * ε * betaOf A m) :
    m.im ^ 2 * betaOf A m ≤ 2 * ((Fintype.card p : ℝ) / Fintype.card n) * alphaOf B A w m *
      (1 + ‖m‖ * ‖cx A‖) ^ 2 * ε * betaOf A m := by
  obtain ⟨i1, i2⟩ := AR_identities hA hR
  set M := Mof B w (phi A m)
  set Y := cx A * Rof A m
  set T := (Rof A m)ᴴ * Y
  set c : ℝ := (Fintype.card n : ℝ)⁻¹ with hc
  set y : ℝ := (Fintype.card p : ℝ) / Fintype.card n with hy
  set G : ℝ := 1 + ‖m‖ * ‖cx A‖
  have hc0 : 0 ≤ c := by positivity
  have hy0 : 0 ≤ y := by positivity
  have hβ := betaOf_nonneg A m
  have hα := alphaOf_nonneg B A w m
  have hcY : c * hs2 Y = betaOf A m := rfl
  have hne : ‖e‖ = 1 := by
    have h := congrArg norm he
    rw [norm_mul, norm_star, norm_one] at h
    nlinarith [norm_nonneg e]
  -- `m ē` is almost real
  set d : ℂ := m * star e - star m * e with hd
  have hd2 : ‖d‖ ^ 2 ≤ y * (2 * ε * alphaOf B A w m) := by
    have e1 : d = ninv n * Matrix.trace (star e • M - e • Mᴴ) := by
      have h1 : star m = ninv n * star (Matrix.trace M) := by
        conv_lhs => rw [hsol]
        rw [star_mul', ninv_eq_real, Complex.star_def, Complex.conj_ofReal]
      rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_conjTranspose,
        smul_eq_mul, smul_eq_mul, hd, h1]
      conv_lhs => rw [hsol]
      ring
    have e2 : ‖d‖ = c * ‖Matrix.trace (star e • M - e • Mᴴ)‖ := by
      rw [e1, norm_mul, ninv, norm_inv, Complex.norm_natCast]
    rw [e2, mul_pow]
    calc c ^ 2 * ‖Matrix.trace (star e • M - e • Mᴴ)‖ ^ 2
        ≤ c ^ 2 * (Fintype.card p * hs2 (star e • M - e • Mᴴ)) :=
          mul_le_mul_of_nonneg_left (norm_trace_sq_le_card _) (sq_nonneg _)
      _ = y * (c * hs2 (star e • M - e • Mᴴ)) := by rw [hy, div_eq_mul_inv, ← hc]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hP hy0
  -- the upper bound for `m Y - m̄ Y*`
  have hsplit : m • Y - star m • Yᴴ =
      (m * star e) • (e • Y - star e • Yᴴ) + (d * star e) • Yᴴ := by
    rw [smul_sub, smul_smul, smul_smul, mul_assoc, he, mul_one, hd, sub_mul, mul_assoc (star m),
      mul_comm e, he, mul_one, sub_smul]
    abel
  have hup : c * hs2 (m • Y - star m • Yᴴ) ≤ 8 * (y * alphaOf B A w m) * ε * betaOf A m := by
    have h1 := hs2_add_le ((m * star e) • (e • Y - star e • Yᴴ)) ((d * star e) • Yᴴ)
    rw [← hsplit, hs2_smul, hs2_smul, hs2_conjTranspose, norm_mul, norm_mul, norm_star, hne,
      mul_one, mul_one] at h1
    have h2 := norm_m_sq_le hsol
    calc c * hs2 (m • Y - star m • Yᴴ)
        ≤ c * (2 * (‖m‖ ^ 2 * hs2 (e • Y - star e • Yᴴ)) + 2 * (‖d‖ ^ 2 * hs2 Y)) :=
          mul_le_mul_of_nonneg_left h1 hc0
      _ = 2 * (‖m‖ ^ 2 * (c * hs2 (e • Y - star e • Yᴴ))) + 2 * (‖d‖ ^ 2 * betaOf A m) := by
          rw [← hcY]; ring
      _ ≤ 2 * ((y * alphaOf B A w m) * (2 * ε * betaOf A m)) +
          2 * ((y * (2 * ε * alphaOf B A w m)) * betaOf A m) :=
          add_le_add
            (mul_le_mul_of_nonneg_left (mul_le_mul h2 hQ (mul_nonneg hc0 (hs2_nonneg _))
              (mul_nonneg hy0 hα)) two_pos.le)
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd2 hβ) two_pos.le)
      _ = _ := by ring
  -- the lower bound
  have hlow : 4 * m.im ^ 2 * betaOf A m ≤ G ^ 2 * (c * hs2 (m • Y - star m • Yᴴ)) := by
    have h1 : hs2 Y ≤ G ^ 2 * hs2 T := by
      calc hs2 Y = hs2 ((1 + star m • cx A) * T) := by rw [← i2]
        _ ≤ ‖1 + star m • cx A‖ ^ 2 * hs2 T := hs2_mul_le _ _
        _ ≤ G ^ 2 * hs2 T := by
            refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
              (hs2_nonneg _)
            refine (norm_add_le _ _).trans (add_le_add matrix_identity_norm_le_one ?_)
            rw [norm_smul, norm_star]
    have h2 : ‖m - star m‖ ^ 2 = 4 * m.im ^ 2 := by
      rw [Complex.star_def, Complex.sub_conj, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
      ring
    rw [i1, hs2_smul, h2, ← hcY]
    calc 4 * m.im ^ 2 * (c * hs2 Y) ≤ 4 * m.im ^ 2 * (c * (G ^ 2 * hs2 T)) := by gcongr
      _ = _ := by ring
  have h3 := mul_le_mul_of_nonneg_left hup (sq_nonneg G)
  linarith

/-- A solution of the scalar system with positive imaginary parts satisfies
`Im m · Im h ≤ 2 (p/n) (1 + |m| ‖A‖)² |1 - S₁S₂|`, where `h = w - φ(m)`. -/
theorem im_mul_im_le_D (hB : Bᵀ = B) (hA : Aᵀ = A) {w m : ℂ} (hw : 0 < w.im) (hm : 0 < m.im)
    (hsol : m = ninv n * Matrix.trace (Mof B w (phi A m)))
    (hR : IsUnit (1 + m • cx A)) (hM : IsUnit (cx B + (phi A m - w) • (1 : Matrix p p ℂ))) :
    m.im * (w - phi A m).im ≤ 2 * ((Fintype.card p : ℝ) / Fintype.card n) *
      (1 + ‖m‖ * ‖cx A‖) ^ 2 * ‖1 - Sfac1 B A w m m * Sfac2 A m m‖ := by
  obtain ⟨hIm, hab, hS1, hS2⟩ := alpha_beta_facts hB hA hw hm hsol hR hM
  set ε := ‖1 - Sfac1 B A w m m * Sfac2 A m m‖ with hε
  set y : ℝ := (Fintype.card p : ℝ) / Fintype.card n
  set G : ℝ := 1 + ‖m‖ * ‖cx A‖
  have hy0 : 0 ≤ y := by positivity
  have hε0 : 0 ≤ ε := norm_nonneg _
  have hα0 := alphaOf_nonneg B A w m
  have hβ0 := betaOf_nonneg A m
  have hαp : 0 < alphaOf B A w m := by
    refine lt_of_le_of_ne hα0 fun h => ?_
    rw [← h, mul_zero] at hIm
    exact hm.ne' hIm
  have hG1 : 1 ≤ G ^ 2 := one_le_pow₀ (by simp only [G]; nlinarith [norm_nonneg m, norm_nonneg (cx A)])
  have key : m.im ^ 2 ≤ 2 * y * alphaOf B A w m * G ^ 2 * ε := by
    rcases lt_or_ge ε 1 with h1 | h1
    · obtain ⟨e, he, hS⟩ := exists_half_phase (Sfac1 B A w m m)
      obtain ⟨k1, k2⟩ := phase_align he hS hS1 hS2 hab le_rfl h1
      have hβp : 0 < betaOf A m := by
        refine lt_of_le_of_ne hβ0 fun h => ?_
        have h0 : Sfac2 A m m = 0 := norm_le_zero_iff.mp (h ▸ hS2)
        rw [hε, h0, mul_zero, sub_zero, norm_one] at h1
        exact lt_irrefl _ h1
      have he' : star (star e) * star e = 1 := by rw [star_star, mul_comm]; exact he
      have hn := ninv_eq_real n
      have hP : (Fintype.card n : ℝ)⁻¹ *
          hs2 (star e • Mof B w (phi A m) - e • (Mof B w (phi A m))ᴴ) ≤
            2 * ε * alphaOf B A w m := by
        have e1 : (star e ^ 2 * Sfac1 B A w m m).re = (Fintype.card n : ℝ)⁻¹ *
            (star e ^ 2 * Matrix.trace (Mof B w (phi A m) * Mof B w (phi A m))).re := by
          rw [Sfac1, hn, mul_left_comm, Complex.re_ofReal_mul]
        rw [e1] at k1
        rw [hs2_twist _ he]
        have : (Fintype.card n : ℝ)⁻¹ * hs2 (Mof B w (phi A m)) = alphaOf B A w m := rfl
        linarith
      have hQ : (Fintype.card n : ℝ)⁻¹ *
          hs2 (e • (cx A * Rof A m) - star e • (cx A * Rof A m)ᴴ) ≤ 2 * ε * betaOf A m := by
        have e0 : cx A * Rof A m * cx A * Rof A m = (cx A * Rof A m) * (cx A * Rof A m) := by
          simp only [mul_assoc]
        have e1 : (e ^ 2 * Sfac2 A m m).re = (Fintype.card n : ℝ)⁻¹ *
            (e ^ 2 * Matrix.trace ((cx A * Rof A m) * (cx A * Rof A m))).re := by
          rw [Sfac2, e0, hn, mul_left_comm, Complex.re_ofReal_mul]
        rw [e1] at k2
        have h2 := hs2_twist (cx A * Rof A m) he'
        rw [star_star] at h2
        rw [h2]
        have : (Fintype.card n : ℝ)⁻¹ * hs2 (cx A * Rof A m) = betaOf A m := rfl
        linarith
      exact le_of_mul_le_mul_right (im_sq_mul_beta_le hA he hsol hR hP hQ) hβp
    · have h2 := norm_m_sq_le hsol
      have h3 : m.im ^ 2 ≤ ‖m‖ ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm m) 2
      have h4 : 0 ≤ y * alphaOf B A w m := mul_nonneg hy0 hα0
      have h5 : 1 ≤ G ^ 2 * ε := by nlinarith
      calc m.im ^ 2 ≤ y * alphaOf B A w m * 1 := by rw [mul_one]; exact h3.trans h2
        _ ≤ y * alphaOf B A w m * (G ^ 2 * ε) := mul_le_mul_of_nonneg_left h5 h4
        _ ≤ 2 * (y * alphaOf B A w m * (G ^ 2 * ε)) := by nlinarith [mul_nonneg h4 (zero_le_one.trans h5)]
        _ = _ := by ring
  refine le_of_mul_le_mul_right ?_ hαp
  calc m.im * (w - phi A m).im * alphaOf B A w m
      = m.im * ((w - phi A m).im * alphaOf B A w m) := by ring
    _ = m.im ^ 2 := by rw [← hIm, sq]
    _ ≤ _ := key
    _ = _ := by ring

end Bound

/-- The bulk lower bound `imhLow ω τ τ₀ * ω * τ₀ / (2 * (1 + 1/(τ₀²ω))²)`. -/
noncomputable def cDbulk (ω τ τ₀ : ℝ) : ℝ :=
  imhLow ω τ τ₀ * ω * τ₀ / (2 * (1 + 1 / (τ₀ * ω) * τ₀⁻¹) ^ 2)

theorem cDbulk_pos {ω τ τ₀ : ℝ} (hω : 0 < ω) (hτ : 0 < τ) (hτ₀ : 0 < τ₀) : 0 < cDbulk ω τ τ₀ := by
  have := imhLow_pos hω hτ hτ₀
  unfold cDbulk; positivity

/-- On the regular bulk domain, the stability determinant has modulus at least
`cDbulk (omegaB c τ') τ τ₀` under the matrix norm and aspect ratio bounds. -/
theorem D_lower_bulk {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
    [Nonempty p] [Nonempty n] {B : Matrix p p ℝ} {A : Matrix n n ℝ} {l u τ τ' τ₀ : ℝ} {c : ℝ → ℝ}
    (hB : Bᵀ = B) (hA : Aᵀ = A) (hτ : 0 < τ) (hτ' : 0 < τ') (hτ'1 : τ' < 1)
    (hτ₀ : 0 < τ₀) (hτ₀1 : τ₀ ≤ 1) (hnA : ‖cx A‖ ≤ τ₀⁻¹) (hnB : ‖cx B‖ ≤ τ₀⁻¹)
    (hyL : τ₀ ≤ (Fintype.card p : ℝ) / Fintype.card n)
    (hyU : (Fintype.card p : ℝ) / Fintype.card n ≤ τ₀⁻¹)
    (hreg : RegBulk B A l u τ c) {z : ℂ} (hz : z ∈ ThetaBulk l u τ τ') :
    cDbulk (omegaB c τ') τ τ₀ ≤
      ‖1 - Sfac1 B A z (mdet B A z) (mdet B A z) * Sfac2 A (mdet B A z) (mdet B A z)‖ := by
  obtain ⟨-, ⟨hω, -⟩, hml, -⟩ :=
    bulk_ext_bounds_i hB hA hτ hτ' hτ'1 hτ₀ hτ₀1 hnA hnB hyL hyU hreg hz
  have hω0 := (omegaB_mem hreg hτ' hτ'1).1
  have hz0 := hz.2.2.1
  have hs := mdet_spec hB hA hz0
  have hmain := im_mul_im_le_D hB hA hz0 hs.1 hs.2 (isUnit_one_add_smul hA hs.1)
    (isUnit_Mof_of_im hB hA hz0 hs.1)
  have hm := norm_mdet_le_div hB hA hz0
  set ω := omegaB c τ'
  set m := mdet B A z
  set y : ℝ := (Fintype.card p : ℝ) / Fintype.card n
  set D := ‖1 - Sfac1 B A z m m * Sfac2 A m m‖
  have hD : 0 ≤ D := norm_nonneg _
  have hm' : ‖m‖ ≤ 1 / (τ₀ * ω) := by
    refine hm.trans ?_
    calc y / (z - phi A m).im ≤ τ₀⁻¹ / ω := by gcongr
      _ = _ := by field_simp
  have hlow := imhLow_pos hω0 hτ hτ₀
  have h1 : imhLow ω τ τ₀ * ω ≤ 2 * τ₀⁻¹ * (1 + 1 / (τ₀ * ω) * τ₀⁻¹) ^ 2 * D := by
    calc imhLow ω τ τ₀ * ω ≤ m.im * (z - phi A m).im :=
          mul_le_mul hml hω hω0.le hs.1.le
      _ ≤ 2 * y * (1 + ‖m‖ * ‖cx A‖) ^ 2 * D := hmain
      _ ≤ _ := by gcongr
  rw [cDbulk, div_le_iff₀ (by positivity)]
  calc imhLow ω τ τ₀ * ω * τ₀ ≤ 2 * τ₀⁻¹ * (1 + 1 / (τ₀ * ω) * τ₀⁻¹) ^ 2 * D * τ₀ :=
        mul_le_mul_of_nonneg_right h1 hτ₀.le
    _ = _ := by field_simp

end AnisotropicLocalLaws
