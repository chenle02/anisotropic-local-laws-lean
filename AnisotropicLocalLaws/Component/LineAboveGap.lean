import AnisotropicLocalLaws.Dyson.ImaginaryPartCriterion
import AnisotropicLocalLaws.Dyson.RealBranch

/-! # Resolvent estimates above a gap

`mReal` defines the real Stieltjes integral at a point separated from the limiting measure.
`norm_mdet_sub_le` and `im_mdet_le` control m on the vertical line above that point.
`hs2_M_le` gives a Hilbert-Schmidt bound from the imaginary part of m.
-/

open MeasureTheory Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

/-- The point `E + iη`. -/
noncomputable def zpt (E η : ℝ) : ℂ := (E : ℂ) + (η : ℂ) * Complex.I

theorem zpt_im (E η : ℝ) : (zpt E η).im = η := by simp [zpt]

theorem zpt_sub (E η : ℝ) : ‖zpt E η - E‖ = |η| := by simp [zpt]

theorem norm_zpt_le (E η : ℝ) : ‖zpt E η‖ ≤ |E| + |η| := by
  refine (norm_add_le _ _).trans ?_
  simp

/-! ### Matrix facts -/

section Mat
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `‖X‖² ≤ Σ|X_{ij}|²`. -/
theorem norm_sq_le_hs2 (X : Matrix ι ι ℂ) : ‖X‖ ≤ √(hs2 X) := by
  refine matrix_norm_le_of_energy X _ (Real.sqrt_nonneg _) fun v => ?_
  rw [Real.sq_sqrt (hs2_nonneg X), vectorEnergy, hs2, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : ‖(X *ᵥ v) i‖ ≤ ∑ j, ‖X i j‖ * ‖v j‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (norm_mul_le _ _))
  calc ‖(X *ᵥ v) i‖ ^ 2 ≤ (∑ j, ‖X i j‖ * ‖v j‖) ^ 2 := by gcongr
    _ ≤ (∑ j, ‖X i j‖ ^ 2) * ∑ j, ‖v j‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := rfl

/-- If `X` is invertible, `‖X⁻¹‖ ≤ K` and `K ‖X - Y‖ < 1`, then `Y` is invertible. -/
theorem isUnit_of_near {X Y : Matrix ι ι ℂ} {K : ℝ} (hX : IsUnit X) (hK : ‖X⁻¹‖ ≤ K)
    (h : K * ‖X - Y‖ < 1) : IsUnit Y := by
  have h1 : X * X⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hX)
  have h2 : ‖X⁻¹ * (X - Y)‖ < 1 :=
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _))).trans_lt h
  have e : Y = X * (1 - X⁻¹ * (X - Y)) := by
    rw [mul_sub, ← mul_assoc, h1]; simp
  rw [e]
  exact hX.mul (isUnit_one_sub_of_norm_lt_one h2)

end Mat

/-! ### Stieltjes transforms above a real point -/

section Line
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ} {F : Measure ℝ}

/-- `y = p/n`. -/
noncomputable def yr (p n : Type*) [Fintype p] [Fintype n] : ℝ :=
  (Fintype.card p : ℝ) / Fintype.card n

theorem yr_nonneg (p n : Type*) [Fintype p] [Fintype n] : 0 ≤ yr p n := by
  unfold yr; positivity

/-- `m(E) = y ∫ (t - E)⁻¹ F(dt)`, the real value of `m` at a point off the support. -/
noncomputable def mReal (p n : Type*) [Fintype p] [Fintype n] (F : Measure ℝ) (E : ℝ) : ℝ :=
  yr p n * stj F E

/-- If the measure is carried at distance d from E, then
`|m(E + iη) - m(E)| ≤ (p/n) η / d²` for positive η. -/
theorem norm_mdet_sub_le (hF : IsLimitLaw B A F) {E d η : ℝ} (hd : 0 < d)
    (hE : ∀ᵐ t ∂F, d ≤ |t - E|) (hη : 0 < η) :
    ‖mdet B A (zpt E η) - (mReal p n F E : ℂ)‖ ≤ yr p n * η / d ^ 2 := by
  have := hF.1
  have hz : 0 < (zpt E η).im := by rw [zpt_im]; exact hη
  have hge : ∀ t : ℝ, |t - E| ≤ ‖(t : ℂ) - zpt E η‖ := fun t => by
    have := Complex.abs_re_le_norm ((t : ℂ) - zpt E η)
    simpa [zpt] using this
  have hb1 : ∀ᵐ (t : ℝ) ∂F, ‖((t : ℂ) - zpt E η)⁻¹‖ ≤ d⁻¹ := hE.mono fun t ht => by
    rw [norm_inv]; exact inv_anti₀ hd (ht.trans (hge t))
  have hb2 : ∀ᵐ (t : ℝ) ∂F, ‖(((t - E)⁻¹ : ℝ) : ℂ)‖ ≤ d⁻¹ := hE.mono fun t ht => by
    rw [Complex.norm_real]; exact norm_inv_le_of_le hd ht
  have hi1 : Integrable (fun t : ℝ => ((t : ℂ) - zpt E η)⁻¹) F :=
    Integrable.of_bound (by fun_prop) d⁻¹ hb1
  have hi2 : Integrable (fun t : ℝ => (((t - E)⁻¹ : ℝ) : ℂ)) F :=
    (stj_integrable hd hE).ofReal
  have e : mdet B A (zpt E η) - (mReal p n F E : ℂ) =
      (yr p n : ℂ) * ∫ t, (((t : ℂ) - zpt E η)⁻¹ - (((t - E)⁻¹ : ℝ) : ℂ)) ∂F := by
    rw [integral_sub hi1 hi2, hF.2 _ hz, mReal, stj, integral_complex_ofReal, yr]; push_cast; ring
  have hint : ‖∫ t, (((t : ℂ) - zpt E η)⁻¹ - (((t - E)⁻¹ : ℝ) : ℂ)) ∂F‖ ≤ η / d ^ 2 := by
    have := norm_integral_le_of_norm_le_const (μ := F) (C := η / d ^ 2)
      (f := fun t : ℝ => (((t : ℂ) - zpt E η)⁻¹ - (((t - E)⁻¹ : ℝ) : ℂ)))
      ((hE.and (hb1.and hb2)).mono fun t ⟨h0, h1, h2⟩ => by
        have n1 : (t : ℂ) - zpt E η ≠ 0 := by
          rw [← norm_pos_iff]; exact hd.trans_le (h0.trans (hge t))
        have n2 : (t : ℂ) - E ≠ 0 := by
          rw [← Complex.ofReal_sub, Complex.ofReal_ne_zero, ← abs_pos]; linarith
        have e3 : ((t : ℂ) - zpt E η)⁻¹ - (((t - E)⁻¹ : ℝ) : ℂ) =
            (zpt E η - E) * (((t : ℂ) - zpt E η)⁻¹ * (((t - E)⁻¹ : ℝ) : ℂ)) := by
          push_cast; field_simp; ring
        rw [e3, norm_mul, zpt_sub, abs_of_pos hη, norm_mul, div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_left ?_ hη.le
        calc _ ≤ d⁻¹ * d⁻¹ := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          _ = (d ^ 2)⁻¹ := by rw [pow_two, mul_inv])
    simpa using this
  rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (yr_nonneg p n), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hint (yr_nonneg p n)

/-- If the measure is carried at distance d from E, then
`Im m(E + iη) ≤ (p/n) η / d²` for positive η. -/
theorem im_mdet_le (hF : IsLimitLaw B A F) {E d η : ℝ} (hd : 0 < d)
    (hE : ∀ᵐ t ∂F, d ≤ |t - E|) (hη : 0 < η) :
    (mdet B A (zpt E η)).im ≤ yr p n * η / d ^ 2 := by
  refine le_trans ?_ (norm_mdet_sub_le hF hd hE hη)
  have := Complex.abs_im_le_norm (mdet B A (zpt E η) - (mReal p n F E : ℂ))
  rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at this
  exact (le_abs_self _).trans this

variable [Nonempty p] [Nonempty n]

/-- `h(z) = z - φ(m(z))`. -/
noncomputable def hdet (B : Matrix p p ℝ) (A : Matrix n n ℝ) (z : ℂ) : ℂ := z - phi A (mdet B A z)

omit [DecidableEq p] [DecidableEq n] in
theorem yr_pos : 0 < yr p n := by
  unfold yr
  exact div_pos (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast Fintype.card_pos)

section Point
variable {z : ℂ}

/-- `η ≤ Im h(z)`. -/
theorem im_le_im_hdet (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) : z.im ≤ (hdet B A z).im := by
  have := im_phi_nonpos hA (mdet_spec hB hA hz).1
  rw [hdet, Complex.sub_im]; linarith

theorem isUnit_M (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) :
    IsUnit (cx B + (phi A (mdet B A z) - z) • (1 : Matrix p p ℂ)) :=
  isUnit_Mof_of_im hB hA hz (mdet_spec hB hA hz).1

/-- `n⁻¹ Σ|M_{ij}|² ≤ Im m / η`. -/
theorem hs2_M_le (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) :
    z.im * ((Fintype.card n : ℝ)⁻¹ * hs2 (Mof B z (phi A (mdet B A z)))) ≤ (mdet B A z).im := by
  rw [im_m_eq hB hA hz (mdet_spec hB hA hz)]
  exact mul_le_mul_of_nonneg_right (im_le_im_hdet hB hA hz)
    (mul_nonneg (by positivity) (hs2_nonneg _))

/-- `y (b + c)⁻² Im h ≤ Im m` when `‖B‖ ≤ b` and `|h| ≤ c`, where `y = p/n`. -/
theorem im_hdet_le (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) {b c : ℝ} (hb : ‖cx B‖ ≤ b)
    (hc : ‖hdet B A z‖ ≤ c) :
    yr p n / (b + c) ^ 2 * (hdet B A z).im ≤ (mdet B A z).im :=
  im_mdet_ge hB hA hz (add_le_add hb hc)

/-- `n⁻¹ Σ|(AR)_{ij}|² Im m ≤ Im h`. -/
theorem hs2_AR_le (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) :
    (mdet B A z).im * ((Fintype.card n : ℝ)⁻¹ * hs2 (cx A * Rof A (mdet B A z))) ≤
      (hdet B A z).im := by
  have hm := (mdet_spec hB hA hz).1
  have h := im_trace_ARof hA (isUnit_one_add_smul hA hm)
  rw [hdet, Complex.sub_im, phi, ninv_eq_ofReal, Complex.im_ofReal_mul, h]
  linarith

end Point
end Line
end AnisotropicLocalLaws
