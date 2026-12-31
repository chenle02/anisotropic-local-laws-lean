import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import AnisotropicLocalLaws.Examples.HeavyEntry

/-! # Student density kernels and polynomial bounds

`studentKernel` defines the even Student kernel with scale parameter `ν - 2`.
`studentKernel_tail_bounds` compares it with `x^(-ν - 1)` on the positive tail.
`studentKernel_integrable` proves integrability on the positive half-line for `ν > 4`.
`studentMass_pos` proves positivity of the normalizing integral.
-/

open MeasureTheory Filter Set
open scoped Topology

namespace AnisotropicLocalLaws

/-- The Student kernel `(1 + x²/(ν - 2))^(-(ν + 1)/2)`. -/
noncomputable def studentKernel (ν x : ℝ) : ℝ :=
  (1 + x ^ 2 / (ν - 2)) ^ (-(ν + 1) / 2)

/-- The Student kernel is even. -/
theorem studentKernel_even (ν x : ℝ) : studentKernel ν (-x) = studentKernel ν x := by
  simp only [studentKernel, neg_sq]

/-- For `ν > 4`, the Student kernel is positive at every real argument. -/
theorem studentKernel_pos {ν : ℝ} (hν : 4 < ν) (x : ℝ) : 0 < studentKernel ν x := by
  apply Real.rpow_pos_of_pos
  have : 0 ≤ x ^ 2 / (ν - 2) := div_nonneg (sq_nonneg _) (by linarith)
  linarith

/-- For `ν > 4`, the Student kernel is continuous on the real line. -/
theorem studentKernel_continuous {ν : ℝ} (hν : 4 < ν) : Continuous (studentKernel ν) := by
  apply Continuous.rpow_const
    (continuous_const.add ((continuous_id.pow 2).div_const (ν - 2)))
  intro x
  left
  change 1 + x ^ 2 / (ν - 2) ≠ 0
  have : 0 ≤ x ^ 2 / (ν - 2) := div_nonneg (sq_nonneg _) (by linarith)
  linarith

/-- For `ν > 4` and `|x| ≥ 1`, two explicit power kernels bound the Student kernel. -/
theorem studentKernel_power_bounds {ν x : ℝ} (hν : 4 < ν) (hx : 1 ≤ |x|) :
    ((1 + (ν - 2)⁻¹) * x ^ 2) ^ (-(ν + 1) / 2) ≤ studentKernel ν x ∧
    studentKernel ν x ≤ (x ^ 2 / (ν - 2)) ^ (-(ν + 1) / 2) := by
  have ha : 0 < ν - 2 := by linarith
  have he : -(ν + 1) / 2 ≤ 0 := by linarith
  have hx2 : 1 ≤ x ^ 2 := by nlinarith [sq_abs x]
  have hb : 0 < 1 + x ^ 2 / (ν - 2) := by positivity
  have hlow : x ^ 2 / (ν - 2) ≤ 1 + x ^ 2 / (ν - 2) := by linarith
  have hupp : 1 + x ^ 2 / (ν - 2) ≤ (1 + (ν - 2)⁻¹) * x ^ 2 := by
    rw [div_eq_mul_inv]
    nlinarith
  constructor
  · exact Real.rpow_le_rpow_of_nonpos hb hupp he
  · exact Real.rpow_le_rpow_of_nonpos (div_pos (by linarith) ha) hlow he

/-- The coefficient `(1 + (ν - 2)⁻¹)^(-(ν + 1)/2)` in the lower kernel comparison. -/
noncomputable def studentLo (ν : ℝ) : ℝ := (1 + (ν - 2)⁻¹) ^ (-(ν + 1) / 2)

/-- The coefficient `((ν - 2)⁻¹)^(-(ν + 1)/2)` in the upper kernel comparison. -/
noncomputable def studentHi (ν : ℝ) : ℝ := ((ν - 2)⁻¹) ^ (-(ν + 1) / 2)

/-- A quadratic power kernel factors into a power of its coefficient
and the power `x^(-ν - 1)` when both factors are nonnegative. -/
theorem student_power_factor {ν b x : ℝ} (hb : 0 ≤ b) (hx : 0 ≤ x) :
    (b * x ^ 2) ^ (-(ν + 1) / 2) = b ^ (-(ν + 1) / 2) * x ^ (-ν - 1) := by
  rw [Real.mul_rpow hb (sq_nonneg _), ← Real.rpow_natCast x 2, ← Real.rpow_mul hx]
  congr 2
  norm_num
  ring

/-- For `ν > 4`, the lower comparison coefficient is positive. -/
theorem studentLo_pos {ν : ℝ} (hν : 4 < ν) : 0 < studentLo ν := by
  apply Real.rpow_pos_of_pos
  have : 0 < (ν - 2)⁻¹ := inv_pos.mpr (by linarith)
  linarith

/-- For `ν > 4` and `x ≥ 1`, the kernel lies between
`studentLo ν * x^(-ν - 1)` and `studentHi ν * x^(-ν - 1)`. -/
theorem studentKernel_tail_bounds {ν x : ℝ} (hν : 4 < ν) (hx : 1 ≤ x) :
    studentLo ν * x ^ (-ν - 1) ≤ studentKernel ν x ∧
    studentKernel ν x ≤ studentHi ν * x ^ (-ν - 1) := by
  have hp := studentKernel_power_bounds hν (by rwa [abs_of_nonneg (by linarith : 0 ≤ x)])
  have ha : 0 < ν - 2 := by linarith
  have hl : ((1 + (ν - 2)⁻¹) * x ^ 2) ^ (-(ν + 1) / 2) =
      studentLo ν * x ^ (-ν - 1) := student_power_factor (by positivity) (by linarith)
  have hu : (x ^ 2 / (ν - 2)) ^ (-(ν + 1) / 2) =
      studentHi ν * x ^ (-ν - 1) := by
    simpa only [studentHi, div_eq_mul_inv, mul_comm] using
      (student_power_factor (ν := ν) (inv_nonneg.mpr ha.le) (show 0 ≤ x by linarith))
  rw [hl, hu] at hp
  exact hp

/-- For `ν > 4`, the Student kernel is integrable on the positive half-line. -/
theorem studentKernel_integrable {ν : ℝ} (hν : 4 < ν) :
    IntegrableOn (studentKernel ν) (Ioi 0) := by
  have hc : IntegrableOn (studentKernel ν) (Icc 0 1) volume :=
    (studentKernel_continuous hν).integrableOn_Icc
  have ht : IntegrableOn (studentKernel ν) (Ioi 1) := by
    apply ((integrableOn_Ioi_rpow_of_lt (by linarith : -ν - 1 < -1) zero_lt_one).const_mul
      (studentHi ν)).mono' (studentKernel_continuous hν).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (studentKernel_pos hν x)]
    exact (studentKernel_tail_bounds hν hx.le).2
  apply (hc.union ht).mono_set
  intro x hx
  by_cases h : x ≤ 1
  · exact Or.inl ⟨hx.le, h⟩
  · exact Or.inr (lt_of_not_ge h)

/-- The integral of the Student kernel over the positive half-line. -/
noncomputable def studentMass (ν : ℝ) : ℝ := ∫ x in Ioi 0, studentKernel ν x

/-- For `ν > 4`, the normalizing integral is positive. -/
theorem studentMass_pos {ν : ℝ} (hν : 4 < ν) : 0 < studentMass ν := by
  apply (integral_pos_iff_support_of_nonneg (fun x => (studentKernel_pos hν x).le)
    (studentKernel_integrable hν)).mpr
  have he : Function.support (studentKernel ν) = univ := by
    ext x
    simp [Function.mem_support, (studentKernel_pos hν x).ne']
  rw [he, Measure.restrict_apply_univ, Real.volume_Ioi]
  norm_num

end AnisotropicLocalLaws
