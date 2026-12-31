import AnisotropicLocalLaws.Stieltjes.SpectralPoisson

/-! # A local eigenvalue count from the resolvent

`spectral_local_count` bounds the number of eigenvalues within distance `r > 0`
of a real point by `2r` times the imaginary resolvent trace at height `r`.
-/

open MeasureTheory Set Matrix
open scoped BigOperators

namespace AnisotropicLocalLaws

open AnisotropicLocalLaws

theorem spectral_local_count {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (u r : ℝ) (hr : 0 < r) :
    ((Finset.univ.filter (fun i => |hH.eigenvalues i-u| ≤ r)).card : ℝ) ≤
      2*r*(Matrix.trace ((H-((u : ℂ)+Complex.I*r) • 1)⁻¹)).im := by
  classical
  rw [resolvent_im_poisson H hH u r hr, ← mul_assoc, Finset.mul_sum]
  have hcard : ((Finset.univ.filter (fun i => |hH.eigenvalues i-u| ≤ r)).card : ℝ) =
      ∑ i ∈ Finset.univ.filter (fun i => |hH.eigenvalues i-u| ≤ r), (1 : ℝ) := by simp
  rw [hcard]
  apply le_trans (Finset.sum_le_sum (fun i hi => ?_))
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i _ _ => ?_))
  · have hh := (Finset.mem_filter.mp hi).2
    have hs : (u-hH.eigenvalues i)^2 ≤ r^2 := by
      have h := sq_le_sq₀ (abs_nonneg (hH.eigenvalues i-u)) hr.le |>.mpr hh
      rw [sq_abs] at h
      nlinarith
    unfold poisson
    have hp : 0 < Real.pi * ((u-hH.eigenvalues i)^2+r^2) := by positivity
    rw [← mul_div_assoc, le_div_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_left hs Real.pi_pos.le]
  · unfold poisson
    positivity

end AnisotropicLocalLaws
