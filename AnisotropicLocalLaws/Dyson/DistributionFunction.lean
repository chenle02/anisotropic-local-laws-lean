import AnisotropicLocalLaws.Dyson.AtomMass

/-! # Continuity of the deterministic distribution function

`cdf_continuous_of_no_atom` proves continuity at a point with zero singleton mass.
`detLaw_cdf_continuous` applies this to the deterministic law when the eigenvalue
multiplicity in B does not exceed the rank of A.
-/

open MeasureTheory ProbabilityTheory Filter Set Topology Function
open scoped Matrix

namespace AnisotropicLocalLaws

/-- The distribution function of a probability measure is continuous at a point
with zero singleton mass. -/
theorem cdf_continuous_of_no_atom (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {E : ℝ} (hE : μ {E} = 0) :
    ContinuousAt (fun t : ℝ => μ.real (Iic t)) E := by
  have hs : ENNReal.ofReal (cdf μ E - leftLim (cdf μ) E) = 0 := by
    rw [← StieltjesFunction.measure_singleton, measure_cdf]
    exact hE
  have heq : leftLim (cdf μ) E = cdf μ E := by
    apply le_antisymm ((cdf μ).mono.leftLim_le le_rfl)
    exact sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp hs)
  have hc : ContinuousAt (cdf μ) E := by
    apply continuousAt_iff_continuous_left'_right'.mpr
    exact ⟨(cdf μ).mono.continuousWithinAt_Iio_iff_leftLim_eq.mpr heq,
      ((cdf μ).right_continuous E).mono Ioi_subset_Ici_self⟩
  have he : (fun t : ℝ => μ.real (Iic t)) = (cdf μ : ℝ → ℝ) := by
    funext t
    exact (cdf_eq_real μ t).symm
  rw [he]
  exact hc

variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  [Nonempty p] [Nonempty n] {B : Matrix p p ℝ} {A : Matrix n n ℝ}

/-- For real symmetric A and B, the deterministic distribution function is continuous
where the multiplicity in B is at most the rank of A. -/
theorem detLaw_cdf_continuous (hB : Bᵀ = B) (hA : Aᵀ = A)
    {E : ℝ} (hE : kerDim B E ≤ A.rank) :
    ContinuousAt (fun t : ℝ => (detLaw B A).real (Iic t)) E := by
  apply cdf_continuous_of_no_atom
  apply (measureReal_eq_zero_iff).mp
  rw [detLaw_atom_mass hB hA E]
  have hcast : (kerDim B E : ℝ) ≤ A.rank := by exact_mod_cast hE
  rw [max_eq_right (sub_nonpos.mpr hcast), mul_zero]

end AnisotropicLocalLaws
