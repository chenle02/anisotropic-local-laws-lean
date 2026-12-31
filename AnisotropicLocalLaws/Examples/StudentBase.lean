import AnisotropicLocalLaws.Examples.StudentKernel

/-! # A symmetric law from the Student kernel

`studentHalf` scales the positive half-kernel by its normalizing integral.
`studentBase` symmetrizes that measure by a fair sign.
`studentBase_tail_bounds` gives two-sided polynomial tails for `ν > 4`.
`studentBase_sq_pos` proves positivity of its second moment.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace AnisotropicLocalLaws

/-- The positive half-kernel measure scaled by the inverse normalizing mass. -/
noncomputable def studentHalf (ν : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (studentMass ν))⁻¹ •
    (volume.restrict (Ioi 0)).withDensity (fun x => ENNReal.ofReal (studentKernel ν x))

/-- The average of the positive half-kernel measure and its reflection. -/
noncomputable def studentBase (ν : ℝ) : Measure ℝ :=
  (2⁻¹ : ℝ≥0∞) • (studentHalf ν + (studentHalf ν).map (fun x => -x))

/-- For `ν > 4`, the measure of a measurable set under the positive half-law
is its kernel integral divided by the normalizing mass. -/
theorem studentHalf_real {ν : ℝ} (hν : 4 < ν) {S : Set ℝ} (hS : MeasurableSet S) :
    (studentHalf ν).real S = (studentMass ν)⁻¹ * ∫ x in S ∩ Ioi 0, studentKernel ν x := by
  rw [studentHalf, measureReal_ennreal_smul_apply, withDensity_real_apply _ hS,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (studentMass_pos hν).le]
  have hi : IntegrableOn (studentKernel ν) (S ∩ Ioi 0) :=
    (studentKernel_integrable hν).mono_set inter_subset_right
  rw [Measure.restrict_restrict hS, ← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun x => (studentKernel_pos hν x).le),
    ENNReal.toReal_ofReal (integral_nonneg fun x => (studentKernel_pos hν x).le)]

/-- For `ν > 4`, the positive half-law is a probability measure. -/
theorem studentHalf_prob {ν : ℝ} (hν : 4 < ν) : IsProbabilityMeasure (studentHalf ν) := by
  constructor
  rw [← ENNReal.toReal_eq_one_iff]
  change (studentHalf ν).real univ = 1
  rw [studentHalf_real hν MeasurableSet.univ, univ_inter]
  exact inv_mul_cancel₀ (studentMass_pos hν).ne'

/-- For `ν > 4`, the symmetric Student kernel law is a probability measure. -/
theorem studentBase_prob {ν : ℝ} (hν : 4 < ν) : IsProbabilityMeasure (studentBase ν) := by
  let := studentHalf_prob hν
  refine ⟨?_⟩
  simp only [studentBase, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
    measure_univ, smul_eq_mul]
  rw [one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

/-- The symmetric Student kernel measure is invariant under reflection. -/
theorem studentBase_symm (ν : ℝ) : (studentBase ν).map (fun x => -x) = studentBase ν := by
  have hneg : Measurable fun x : ℝ => -x := continuous_neg.measurable
  have hid : ((fun x : ℝ => -x) ∘ fun x : ℝ => -x) = id := by
    funext x
    exact neg_neg x
  unfold studentBase
  rw [Measure.map_smul _ hneg.aemeasurable, Measure.map_add _ _ hneg,
    Measure.map_map hneg hneg, hid, Measure.map_id, add_comm]

/-- For `ν > 4` and a nonnegative threshold, the absolute-tail probability
is the positive-tail kernel integral divided by the normalizing mass. -/
theorem studentBase_tail_integral {ν s : ℝ} (hν : 4 < ν) (hs : 0 ≤ s) :
    (studentBase ν).real {x | s < |x|} =
      (studentMass ν)⁻¹ * ∫ x in Ioi s, studentKernel ν x := by
  have hneg : Measurable fun x : ℝ => -x := continuous_neg.measurable
  have hpre : (fun x : ℝ => -x) ⁻¹' {x | s < |x|} = {x | s < |x|} := by
    ext x
    simp only [mem_preimage, mem_ofPred_eq, abs_neg]
  have he : studentBase ν {x | s < |x|} = studentHalf ν {x | s < |x|} := by
    simp only [studentBase, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [Measure.map_apply hneg (measurableSet_abs_gt s), hpre, ← two_mul, ← mul_assoc,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  change (studentBase ν {x | s < |x|}).toReal = _
  rw [he]
  change (studentHalf ν).real {x | s < |x|} = _
  rw [studentHalf_real hν (measurableSet_abs_gt s)]
  have hset : {x : ℝ | s < |x|} ∩ Ioi 0 = Ioi s := by
    ext x
    constructor
    · rintro ⟨hx, hx0⟩
      simpa only [mem_ofPred_eq, mem_Ioi, abs_of_pos (show 0 < x from hx0)] using hx
    · intro hx
      have hx0 : 0 < x := lt_of_le_of_lt hs hx
      exact ⟨by simpa only [mem_ofPred_eq, mem_Ioi, abs_of_pos (show 0 < x from hx0)] using hx, hx0⟩
  rw [hset]

/-- For `ν > 4` and `s > 0`, the integral of `b x^(-ν - 1)` over `(s, ∞)`
equals `b s^(-ν)/ν`. -/
theorem student_power_integral {ν s b : ℝ} (hν : 4 < ν) (hs : 0 < s) :
    (∫ x in Ioi s, b * x ^ (-ν - 1)) = b / ν * s ^ (-ν) := by
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hs]
  have he : -ν - 1 + 1 = -ν := by ring
  rw [he]
  field_simp

/-- For `ν > 4`, the absolute tail beyond `s ≥ 1` lies between
the stated multiples of `s^(-ν)`. -/
theorem studentBase_tail_bounds {ν s : ℝ} (hν : 4 < ν) (hs : 1 ≤ s) :
    (studentLo ν / ν / studentMass ν) * s ^ (-ν) ≤ (studentBase ν).real {x | s < |x|} ∧
    (studentBase ν).real {x | s < |x|} ≤ (studentHi ν / ν / studentMass ν) * s ^ (-ν) := by
  have hs0 : 0 < s := by linarith
  have hi : IntegrableOn (studentKernel ν) (Ioi s) :=
    (studentKernel_integrable hν).mono_set (Ioi_subset_Ioi hs0.le)
  have hp := integrableOn_Ioi_rpow_of_lt (by linarith : -ν - 1 < -1) hs0
  have hL : (∫ x in Ioi s, studentLo ν * x ^ (-ν - 1)) ≤
      ∫ x in Ioi s, studentKernel ν x := by
    apply integral_mono_ae (hp.const_mul _) hi
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact (studentKernel_tail_bounds hν (hs.trans hx.le)).1
  have hU : (∫ x in Ioi s, studentKernel ν x) ≤
      ∫ x in Ioi s, studentHi ν * x ^ (-ν - 1) := by
    apply integral_mono_ae hi (hp.const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact (studentKernel_tail_bounds hν (hs.trans hx.le)).2
  rw [student_power_integral hν hs0] at hL hU
  rw [studentBase_tail_integral hν hs0.le]
  constructor
  · simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
      mul_le_mul_of_nonneg_left hL (inv_nonneg.mpr (studentMass_pos hν).le)
  · simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
      mul_le_mul_of_nonneg_left hU (inv_nonneg.mpr (studentMass_pos hν).le)

/-- For `ν > 4`, the square is integrable under the symmetric Student kernel law. -/
theorem studentBase_integrable_sq {ν : ℝ} (hν : 4 < ν) :
    Integrable (fun x : ℝ => x ^ 2) (studentBase ν) := by
  let := studentBase_prob hν
  have hi := integrable_abs_pow_of_tail_one (ρ := studentBase ν)
    (C := studentHi ν / ν / studentMass ν) (q := ν) (k := 2)
    (by exact_mod_cast (show (2 : ℝ) < ν by linarith))
    (fun s hs => (studentBase_tail_bounds hν hs).2)
  simpa only [sq_abs] using hi

/-- For `ν > 4`, the second moment of the symmetric Student kernel law is positive. -/
theorem studentBase_sq_pos {ν : ℝ} (hν : 4 < ν) :
    0 < ∫ x, x ^ 2 ∂(studentBase ν) := by
  let := studentBase_prob hν
  apply (integral_pos_iff_support_of_nonneg (fun x : ℝ => sq_nonneg x)
    (studentBase_integrable_sq hν)).mpr
  have htail := (studentBase_tail_bounds hν (s := 1) le_rfl).1
  rw [Real.one_rpow, mul_one] at htail
  have hpos : 0 < (studentBase ν).real {x | 1 < |x|} :=
    lt_of_lt_of_le (div_pos (div_pos (studentLo_pos hν) (by linarith)) (studentMass_pos hν)) htail
  have hμ : 0 < studentBase ν {x | 1 < |x|} := by
    exact ENNReal.toReal_pos_iff.mp hpos |>.1
  apply lt_of_lt_of_le hμ
  apply measure_mono
  intro x hx
  change x ^ 2 ≠ 0
  apply pow_ne_zero
  intro he
  norm_num [he] at hx

end AnisotropicLocalLaws
