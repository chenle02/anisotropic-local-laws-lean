import AnisotropicLocalLaws.Examples.StudentBase

/-! # Rescaling a Student law to variance one

`studentScale` is the square root of the second moment of the symmetric kernel measure.
`studentLaw` rescales that measure by division by this parameter.
`studentLaw_var` gives second moment one for `ν > 4`.
`studentLaw_tail_lower` and the upper estimate give polynomial tail bounds after rescaling.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace AnisotropicLocalLaws

/-- The square root of the second moment of the symmetric Student kernel measure. -/
noncomputable def studentScale (ν : ℝ) : ℝ := √(∫ x, x ^ 2 ∂(studentBase ν))

/-- The image of the symmetric Student kernel measure under division by `studentScale ν`. -/
noncomputable def studentLaw (ν : ℝ) : Measure ℝ :=
  (studentBase ν).map (fun x => x / studentScale ν)

/-- For `ν > 4`, the rescaling parameter is positive. -/
theorem studentScale_pos {ν : ℝ} (hν : 4 < ν) : 0 < studentScale ν :=
  Real.sqrt_pos.mpr (studentBase_sq_pos hν)

/-- For `ν > 4`, the square of the rescaling parameter equals the second moment. -/
theorem studentScale_sq {ν : ℝ} (hν : 4 < ν) :
    studentScale ν ^ 2 = ∫ x, x ^ 2 ∂(studentBase ν) :=
  Real.sq_sqrt (studentBase_sq_pos hν).le

/-- For `ν > 4`, the rescaled Student law is a probability measure. -/
theorem studentLaw_prob {ν : ℝ} (hν : 4 < ν) : IsProbabilityMeasure (studentLaw ν) := by
  let := studentBase_prob hν
  unfold studentLaw
  infer_instance

/-- The rescaled Student measure is invariant under reflection. -/
theorem studentLaw_symm (ν : ℝ) : (studentLaw ν).map (fun x => -x) = studentLaw ν := by
  have hm : Measurable (fun x : ℝ => x / studentScale ν) := measurable_id.div_const _
  have hn : Measurable (fun x : ℝ => -x) := continuous_neg.measurable
  have he : ((fun x : ℝ => -x) ∘ fun x => x / studentScale ν) =
      ((fun x : ℝ => x / studentScale ν) ∘ fun x => -x) := by
    funext x
    simp only [Function.comp_apply, neg_div]
  rw [studentLaw, Measure.map_map hn hm, he, ← Measure.map_map hm hn, studentBase_symm]

/-- For `ν > 4`, the rescaled Student law has second moment one. -/
theorem studentLaw_var {ν : ℝ} (hν : 4 < ν) : ∫ x, x ^ 2 ∂(studentLaw ν) = 1 := by
  rw [studentLaw, integral_map (φ := fun x : ℝ => x / studentScale ν) (f := fun x : ℝ => x ^ 2)
    (measurable_id.div_const _).aemeasurable
    (measurable_id.pow_const 2).aestronglyMeasurable]
  simp_rw [div_pow]
  simp_rw [div_eq_mul_inv]
  rw [integral_mul_const, studentScale_sq hν, mul_inv_cancel₀ (studentBase_sq_pos hν).ne']

/-- For `ν > 4`, rescaling multiplies the absolute-tail threshold
by the positive scale parameter. -/
theorem studentLaw_tail {ν s : ℝ} (hν : 4 < ν) :
    (studentLaw ν).real {x | s < |x|} =
      (studentBase ν).real {x | studentScale ν * s < |x|} := by
  rw [studentLaw, map_measureReal_apply (f := fun x : ℝ => x / studentScale ν)
    (measurable_id.div_const _) (measurableSet_abs_gt s)]
  congr 1
  ext x
  simp only [mem_preimage, mem_ofPred_eq, abs_div, abs_of_pos (studentScale_pos hν)]
  rw [lt_div_iff₀ (studentScale_pos hν), mul_comm s]

/-- For `ν > 4`, the rescaled absolute tail beyond `s ≥ 1` is at least
the stated multiple of `s^(-ν)`. -/
theorem studentLaw_tail_lower {ν s : ℝ} (hν : 4 < ν) (hs : 1 ≤ s) :
    ((studentLo ν / ν / studentMass ν) * (max (studentScale ν) 1) ^ (-ν)) * s ^ (-ν) ≤
      (studentLaw ν).real {x | s < |x|} := by
  let := studentBase_prob hν
  have hs0 : 0 < s := by linarith
  have hM : 0 < max (studentScale ν) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMs : 1 ≤ max (studentScale ν) 1 * s :=
    hs.trans (le_mul_of_one_le_left hs0.le (le_max_right _ _))
  have hb := (studentBase_tail_bounds hν hMs).1
  rw [Real.mul_rpow hM.le hs0.le] at hb
  rw [← mul_assoc] at hb
  rw [studentLaw_tail hν]
  apply hb.trans
  exact measureReal_mono (μ := studentBase ν)
    (fun x hx => lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _) hs0.le) hx)
    (measure_ne_top _ _)

/-- For `ν > 4`, the rescaled absolute tail beyond `s ≥ 1` is at most
the stated multiple of `s^(-ν)`. -/
theorem studentLaw_tail_upper {ν s : ℝ} (hν : 4 < ν) (hs : 1 ≤ s) :
    (studentLaw ν).real {x | s < |x|} ≤
      (max (studentHi ν / ν / studentMass ν) 1 * (studentScale ν) ^ (-ν)) * s ^ (-ν) := by
  let := studentBase_prob hν
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < studentScale ν * s := mul_pos (studentScale_pos hν) hs0
  rw [studentLaw_tail hν, mul_assoc, ← Real.mul_rpow (studentScale_pos hν).le hs0.le]
  by_cases ht : 1 ≤ studentScale ν * s
  · exact ((studentBase_tail_bounds hν ht).2).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht0.le _))
  · apply (measureReal_le_one (μ := studentBase ν)).trans
    exact (Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 (le_of_not_ge ht)
      (by linarith)).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg ht0.le _) (le_max_right _ _))

end AnisotropicLocalLaws
