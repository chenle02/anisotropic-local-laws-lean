import AnisotropicLocalLaws.Examples.StudentBase

/-! # Density of the symmetric Student kernel measure

`studentBase_density` identifies the symmetrized half-kernel construction
with the full kernel density scaled by half the inverse positive-half mass.
-/

open MeasureTheory Set
open scoped ENNReal

namespace AnisotropicLocalLaws

/-- The symmetric half-kernel construction equals the full kernel measure
scaled by half the inverse positive-half mass. -/
theorem studentBase_density (ν : ℝ) :
    studentBase ν =
      ((2⁻¹ : ℝ≥0∞) * (ENNReal.ofReal (studentMass ν))⁻¹) •
        volume.withDensity (fun x => ENNReal.ofReal (studentKernel ν x)) := by
  let d : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (studentKernel ν x)
  let μ : Measure ℝ := volume.withDensity d
  have hn : Measurable (fun x : ℝ => -x) := continuous_neg.measurable
  have hsymm : μ.map (fun x => -x) = μ := by
    ext S hS
    rw [Measure.map_apply hn hS]
    change volume.withDensity d ((fun x : ℝ => -x) ⁻¹' S) = volume.withDensity d S
    rw [withDensity_apply _ (hn hS), withDensity_apply _ hS]
    calc
      (∫⁻ x in (fun x : ℝ => -x) ⁻¹' S, d x) =
          ∫⁻ x, ((fun x : ℝ => -x) ⁻¹' S).indicator d x :=
        (lintegral_indicator (hn hS) d).symm
      _ = ∫⁻ x, S.indicator d (-x) := by
        apply lintegral_congr
        intro x
        by_cases hx : -x ∈ S
        · rw [indicator_of_mem (show x ∈ (fun x : ℝ => -x) ⁻¹' S from hx),
            indicator_of_mem hx]
          exact congrArg ENNReal.ofReal (studentKernel_even ν x).symm
        · rw [indicator_of_notMem (show x ∉ (fun x : ℝ => -x) ⁻¹' S from hx),
            indicator_of_notMem hx]
      _ = ∫⁻ x, S.indicator d x :=
        (Measure.measurePreserving_neg (volume : Measure ℝ)).lintegral_comp_emb
          (Homeomorph.neg ℝ).measurableEmbedding _
      _ = ∫⁻ x in S, d x := lintegral_indicator hS d
  have hreflect : (μ.restrict (Ioi 0)).map (fun x => -x) = μ.restrict (Iio 0) := by
    ext S hS
    rw [Measure.map_apply hn hS, Measure.restrict_apply (hn hS), Measure.restrict_apply hS]
    have he : ((fun x : ℝ => -x) ⁻¹' S) ∩ Ioi 0 =
        (fun x : ℝ => -x) ⁻¹' (S ∩ Iio 0) := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_Iio, neg_lt_zero]
    rw [he, ← Measure.map_apply hn (hS.inter measurableSet_Iio), hsymm]
  have hsplit : μ.restrict (Ioi 0) + μ.restrict (Iio 0) = μ := by
    have hdis : Disjoint (Ioi (0 : ℝ)) (Iio 0) := by
      apply disjoint_left.mpr
      intro x hx hx'
      exact lt_asymm (show 0 < x from hx) (show x < 0 from hx')
    have hset : Ioi (0 : ℝ) ∪ Iio 0 = {0}ᶜ := by
      ext x
      simp only [mem_union, mem_Ioi, mem_Iio, mem_compl_iff, mem_singleton_iff]
      constructor
      · rintro (hx | hx) <;> linarith
      · intro hx
        rcases lt_or_gt_of_ne hx with h | h
        · exact Or.inr h
        · exact Or.inl h
    rw [← Measure.restrict_union hdis measurableSet_Iio, hset]
    exact restrict_compl_singleton 0
  change (2⁻¹ : ℝ≥0∞) •
    ((ENNReal.ofReal (studentMass ν))⁻¹ • (volume.restrict (Ioi 0)).withDensity d +
      ((ENNReal.ofReal (studentMass ν))⁻¹ • (volume.restrict (Ioi 0)).withDensity d).map
        (fun x => -x)) = _
  rw [← restrict_withDensity measurableSet_Ioi d]
  change (2⁻¹ : ℝ≥0∞) •
    ((ENNReal.ofReal (studentMass ν))⁻¹ • μ.restrict (Ioi 0) +
      ((ENNReal.ofReal (studentMass ν))⁻¹ • μ.restrict (Ioi 0)).map (fun x => -x)) = _
  rw [Measure.map_smul _ hn.aemeasurable, hreflect, ← smul_add, hsplit, smul_smul]

end AnisotropicLocalLaws
