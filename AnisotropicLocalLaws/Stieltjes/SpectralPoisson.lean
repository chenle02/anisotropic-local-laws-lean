import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import AnisotropicLocalLaws.Stieltjes.PoissonKernel

/-! # Spectral traces and Poisson kernels

`resolvent_trace_spectrum` expresses a Hermitian resolvent trace by its eigenvalues.
`scalar_resolvent_im` identifies each imaginary inverse kernel with a Poisson kernel.
`resolvent_im_poisson` sums this identity for the full trace at positive height.
-/

open MeasureTheory Set Matrix
open scoped BigOperators

namespace AnisotropicLocalLaws

theorem resolvent_trace_spectrum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (z : ℂ) (hz : 0 < z.im) :
    Matrix.trace ((H - z • 1)⁻¹) = ∑ i, ((hH.eigenvalues i : ℂ) - z)⁻¹ := by
  let U := hH.eigenvectorUnitary
  let a : ι → ℂ := fun i => (hH.eigenvalues i : ℂ) - z
  have hu : (U : Matrix ι ι ℂ) * star (U : Matrix ι ι ℂ) = 1 := Unitary.coe_mul_star_self U
  have hv : star (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ) = 1 := Unitary.coe_star_mul_self U
  have hd : diagonal a = diagonal (RCLike.ofReal ∘ hH.eigenvalues) - z • 1 := by
    ext i j
    by_cases h : i = j
    · subst j; simp [a]
    · simp [h]
  have hs : H - z • 1 = (U : Matrix ι ι ℂ) * diagonal a * star (U : Matrix ι ι ℂ) := by
    change H - z • 1 = Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U (diagonal a)
    rw [hd, map_sub, map_smul, map_one]
    rw [← hH.spectral_theorem]
  have ha : ∀ i, a i ≠ 0 := by
    intro i hi
    have hm := congrArg Complex.im hi
    simp [a] at hm
    linarith
  have hi : (diagonal a)⁻¹ = diagonal (fun i => (a i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [diagonal_mul_diagonal]
    simp [ha]
  rw [hs, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    Matrix.inv_eq_right_inv hu, Matrix.inv_eq_right_inv hv, hi]
  rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, hv, one_mul, Matrix.trace_diagonal]

theorem scalar_resolvent_im (lam x eta : ℝ) :
    (((lam : ℂ) - ((x : ℂ) + Complex.I * eta))⁻¹).im =
      Real.pi * poisson eta (x-lam) := by
  simp only [Complex.inv_im, Complex.sub_im, Complex.ofReal_im,
    Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, zero_mul, one_mul, zero_add, zero_sub, neg_neg]
  simp [Complex.normSq_apply, poisson]
  field_simp
  ring

theorem resolvent_im_poisson {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (x eta : ℝ) (he : 0 < eta) :
    (Matrix.trace ((H - ((x : ℂ) + Complex.I * eta) • 1)⁻¹)).im =
      Real.pi * ∑ i, poisson eta (x - hH.eigenvalues i) := by
  rw [resolvent_trace_spectrum H hH _ (by simpa using he)]
  simp only [Complex.im_sum, scalar_resolvent_im, Finset.mul_sum]

end AnisotropicLocalLaws
