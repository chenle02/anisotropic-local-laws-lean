import Mathlib

/-! # An explicit root of a cubic rational map

`gapRoot` defines a complex root associated with the real energy `gapEnergy`.
`gapRoot_facts` proves positivity of its real and imaginary parts and evaluates its norm
and its image under `gapCubicMap`.
-/

open Filter Set
open scoped Topology

namespace AnisotropicLocalLaws

noncomputable def gapEnergy (t : ℝ) : ℝ := t ^ 3 / (1 - t ^ 2)

noncomputable def gapRoot (t : ℝ) : ℂ :=
  ⟨t / (2 * (1 - t ^ 2)), t * √(3 - 4 * t ^ 2) / (2 * (1 - t ^ 2))⟩

noncomputable def gapCubicMap (h : ℂ) : ℂ := h ^ 3 / (h ^ 2 - 1)

/-- For `0 < t` and `t^2 < 3/4`, the explicit root has positive real and imaginary parts,
squared norm `t^2/(1 - t^2)`, and image `gapEnergy t` under the cubic map. -/
theorem gapRoot_facts {t : ℝ} (ht : 0 < t) (ht2 : t ^ 2 < 3 / 4) :
    0 < (gapRoot t).re ∧ 0 < (gapRoot t).im ∧
      Complex.normSq (gapRoot t) = t ^ 2 / (1 - t ^ 2) ∧
      gapCubicMap (gapRoot t) = (gapEnergy t : ℂ) := by
  have hd : 0 < 1 - t ^ 2 := by linarith
  have hD : 0 < 3 - 4 * t ^ 2 := by linarith
  have hr := Real.sq_sqrt hD.le
  have hr' := Real.sq_sqrt (show 0 ≤ 3 - t ^ 2 * 4 by nlinarith)
  have hre : 0 < (gapRoot t).re := div_pos ht (by positivity)
  have him : 0 < (gapRoot t).im := div_pos (mul_pos ht (Real.sqrt_pos.mpr hD)) (by positivity)
  have hnorm : Complex.normSq (gapRoot t) = t ^ 2 / (1 - t ^ 2) := by
    simp only [Complex.normSq_apply, gapRoot]
    field_simp
    nlinarith [hr']
  have hquad : gapRoot t ^ 2 - (t / (1 - t ^ 2) : ℝ) * gapRoot t +
      (t ^ 2 / (1 - t ^ 2) : ℝ) = 0 := by
    apply Complex.ext <;>
      simp only [pow_two, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.zero_re, Complex.zero_im, gapRoot, zero_mul, add_zero, sub_zero] <;>
      field_simp
    · linear_combination -t ^ 2 * hr'
    · ring
  have hden : gapRoot t ^ 2 - 1 ≠ 0 := by
    intro hc
    have hi := congrArg Complex.im hc
    simp only [pow_two, Complex.sub_im, Complex.mul_im, Complex.one_im, Complex.zero_im] at hi
    nlinarith [mul_pos hre him]
  have hdC : (1 : ℂ) - (t : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast hd.ne'
  have hfac : gapRoot t ^ 3 - (gapEnergy t : ℂ) * gapRoot t ^ 2 + (gapEnergy t : ℂ) =
      (gapRoot t + (t : ℂ)) *
        (gapRoot t ^ 2 - (t / (1 - t ^ 2) : ℝ) * gapRoot t +
          (t ^ 2 / (1 - t ^ 2) : ℝ)) := by
    unfold gapEnergy
    push_cast
    field_simp
    ring
  refine ⟨hre, him, hnorm, ?_⟩
  have hc : gapRoot t ^ 3 - (gapEnergy t : ℂ) * gapRoot t ^ 2 + (gapEnergy t : ℂ) = 0 := by
    rw [hfac, hquad, mul_zero]
  unfold gapCubicMap
  rw [div_eq_iff hden]
  linear_combination hc

end AnisotropicLocalLaws
