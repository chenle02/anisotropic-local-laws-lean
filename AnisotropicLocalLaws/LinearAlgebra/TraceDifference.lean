import Mathlib
import AnisotropicLocalLaws.LinearAlgebra.BilinearNorm
import AnisotropicLocalLaws.LinearAlgebra.Frobenius
import AnisotropicLocalLaws.Stieltjes.EmpiricalMeasure

/-! # Continuity bound for Stieltjes transforms

`stieltjes_sub_norm_le` bounds the difference of a finite measure's Stieltjes transform.
The bound uses its total mass and the reciprocals of the two positive imaginary parts.
-/


namespace AnisotropicLocalLaws.TraceDifference

open MeasureTheory Complex AnisotropicLocalLaws.StieltjesTransform

theorem stieltjes_sub_norm_le (μ : Measure ℝ) [IsFiniteMeasure μ] {z w : ℂ}
    (hz : 0 < z.im) (hw : 0 < w.im) :
    ‖stieltjes μ z - stieltjes μ w‖ ≤ ‖z - w‖ * ((z.im)⁻¹ * (w.im)⁻¹) * μ.real Set.univ := by
  rw [stieltjes_apply, stieltjes_apply, ← integral_sub (integrable_stieltjesKernel μ hz)
    (integrable_stieltjesKernel μ hw)]
  refine norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun x => ?_)
  have hz0 := stieltjesKernel_ne_zero hz x
  have hw0 := stieltjesKernel_ne_zero hw x
  have e : ((x : ℂ) - z)⁻¹ - ((x : ℂ) - w)⁻¹ = (z - w) * (((x : ℂ) - z)⁻¹ * ((x : ℂ) - w)⁻¹) := by
    field_simp
    ring
  rw [e, norm_mul, norm_mul]
  gcongr
  · exact norm_stieltjesKernel_le hz x
  · exact norm_stieltjesKernel_le hw x

end AnisotropicLocalLaws.TraceDifference
