import Mathlib.Analysis.InnerProductSpace.LinearMap
import AnisotropicLocalLaws.LinearAlgebra.PencilNorm
import AnisotropicLocalLaws.Stieltjes.SpectralPoisson

/-! # Scalar resolvent height bounds and polarization

`scalar_inverse_height_difference` compares scalar resolvents at two positive heights.
`scalar_inverse_im` computes the imaginary part of a scalar inverse.
`matrix_polarization_four` expresses a bilinear form using four quadratic forms.
-/

open scoped Matrix Matrix.Norms.L2Operator BigOperators InnerProductSpace
open AnisotropicLocalLaws

namespace AnisotropicLocalLaws

theorem complex_polarization_expanded {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (T : V →ₗ[ℂ] V) (u w : V) :
    ⟪u, T w⟫_ℂ =
      (⟪u+w, T (u+w)⟫_ℂ - ⟪u-w, T (u-w)⟫_ℂ -
        Complex.I * ⟪u+Complex.I • w, T (u+Complex.I • w)⟫_ℂ +
        Complex.I * ⟪u-Complex.I • w, T (u-Complex.I • w)⟫_ℂ) / 4 := by
  have h := congrArg star (inner_map_polarization T u w)
  simpa [star_add, star_sub, star_mul, star_div, sub_eq_add_neg, add_assoc, mul_comm] using h

theorem matrix_polarization_expanded {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (u w : ι → ℂ) :
    star u ⬝ᵥ (M *ᵥ w) =
      (star (u+w) ⬝ᵥ (M *ᵥ (u+w)) - star (u-w) ⬝ᵥ (M *ᵥ (u-w)) -
        Complex.I * (star (u+Complex.I • w) ⬝ᵥ (M *ᵥ (u+Complex.I • w))) +
        Complex.I * (star (u-Complex.I • w) ⬝ᵥ (M *ᵥ (u-Complex.I • w)))) / 4 := by
  simpa [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, EuclideanSpace.equiv, dotProduct_comm] using
    complex_polarization_expanded (Matrix.toEuclideanLin M)
      ((EuclideanSpace.equiv ι ℂ).symm u) ((EuclideanSpace.equiv ι ℂ).symm w)

theorem scalar_shift_norm_sq (d eta : ℝ) :
    ‖(d : ℂ) - Complex.I * eta‖^2 = d^2+eta^2 := by
  rw [pow_two, Complex.norm_mul_self_eq_normSq]
  simp [Complex.normSq_apply]
  ring

theorem scalar_shift_norm_pos (d eta : ℝ) (he : 0 < eta) :
    0 < ‖(d : ℂ) - Complex.I * eta‖ := by
  have h := scalar_shift_norm_sq d eta
  nlinarith [norm_nonneg ((d : ℂ) - Complex.I * eta)]

theorem scalar_shift_height_ratio (d eta eta0 : ℝ) (he : 0 < eta) (he0 : eta ≤ eta0) :
    eta * ‖(d : ℂ) - Complex.I * eta0‖ ≤ eta0 * ‖(d : ℂ) - Complex.I * eta‖ := by
  have hp : 0 < eta0 := he.trans_le he0
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, mul_pow, scalar_shift_norm_sq, scalar_shift_norm_sq]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mp
    (projected_height_kernel_comparison d eta eta0 he he0)

theorem scalar_inverse_im (d eta : ℝ) :
    (((d : ℂ) - Complex.I * eta)⁻¹).im = eta / ‖(d : ℂ) - Complex.I * eta‖^2 := by
  rw [scalar_shift_norm_sq]
  simp [Complex.inv_im, Complex.normSq_apply, pow_two]

theorem scalar_inverse_height_difference (d eta eta0 : ℝ)
    (he : 0 < eta) (he0 : eta ≤ eta0) :
    ‖((d : ℂ) - Complex.I * eta)⁻¹ - ((d : ℂ) - Complex.I * eta0)⁻¹‖ ≤
      ((eta0-eta)/eta) * (((d : ℂ) - Complex.I * eta0)⁻¹).im := by
  have hp : 0 < eta0 := he.trans_le he0
  have hn := scalar_shift_norm_pos d eta he
  have hn0 := scalar_shift_norm_pos d eta0 hp
  have hr := scalar_shift_height_ratio d eta eta0 he he0
  have hden : 1 / (‖(d : ℂ) - Complex.I * eta‖ * ‖(d : ℂ) - Complex.I * eta0‖) ≤
      (eta0/eta) / ‖(d : ℂ) - Complex.I * eta0‖^2 := by
    apply (div_le_div_iff₀ (mul_pos hn hn0) (sq_pos_of_pos hn0)).mpr
    rw [one_mul, div_mul_eq_mul_div]
    apply (le_div_iff₀ he).mpr
    nlinarith [mul_le_mul_of_nonneg_right hr hn0.le]
  have hnum : ‖((d : ℂ) - Complex.I * eta0) - ((d : ℂ) - Complex.I * eta)‖ = eta0-eta := by
    have hid : ((d : ℂ) - Complex.I * eta0) - ((d : ℂ) - Complex.I * eta) =
        Complex.I * ((eta-eta0 : ℝ) : ℂ) := by push_cast; ring
    rw [hid, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr he0)]
    ring
  rw [inv_sub_inv (norm_pos_iff.mp hn) (norm_pos_iff.mp hn0), norm_div, norm_mul,
    hnum, scalar_inverse_im]
  have h := mul_le_mul_of_nonneg_left hden (sub_nonneg.mpr he0)
  simpa only [div_eq_mul_inv, one_mul, mul_one, mul_assoc, mul_left_comm, mul_comm] using h

theorem matrix_polarization_four {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (u w : ι → ℂ) :
    star u ⬝ᵥ (M *ᵥ w) = (1/4 : ℂ) * ∑ j : Fin 4,
      (Complex.I^(j : ℕ))⁻¹ *
        (star (u+Complex.I^(j : ℕ) • w) ⬝ᵥ (M *ᵥ (u+Complex.I^(j : ℕ) • w))) := by
  rw [matrix_polarization_expanded]
  norm_num [Fin.sum_univ_four, pow_succ, Complex.I_sq, sub_eq_add_neg]
  ring

end AnisotropicLocalLaws
