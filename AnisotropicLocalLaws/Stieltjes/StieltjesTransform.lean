import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.ResolventTransform

/-! # Stieltjes transforms in the upper half-plane

`stieltjes` defines the inverse-kernel integral of a real measure.
`integrable_stieltjesKernel` proves integrability against finite measures at positive height.
`im_stieltjes_pos` gives Herglotz positivity for nonzero finite measures.
`norm_stieltjes_le` bounds the transform by total mass divided by height.

The declarations of this module were ported, with a changed namespace, from
[rmt-foundations-lean](https://github.com/chenle02/rmt-foundations-lean) (Apache-2.0).
-/

namespace AnisotropicLocalLaws.StieltjesTransform
/-! ### The inverse kernel -/


open MeasureTheory Complex

variable {μ : Measure ℝ} {z : ℂ}

/-- The Stieltjes transform of a measure on `ℝ`, `m z = ∫ (x - z)⁻¹ dμ`.  This
is mathlib's `MeasureTheory.resolventTransform` for the pair `(ℝ, ℂ)`, written
out; see `stieltjes_eq_resolventTransform`. -/
noncomputable def stieltjes (μ : Measure ℝ) (z : ℂ) : ℂ :=
  ∫ x : ℝ, ((x : ℂ) - z)⁻¹ ∂μ

theorem stieltjes_apply (μ : Measure ℝ) (z : ℂ) :
    stieltjes μ z = ∫ x : ℝ, ((x : ℂ) - z)⁻¹ ∂μ := rfl

/-- The wrapper agrees with mathlib's general resolvent transform. -/
theorem stieltjes_eq_resolventTransform (μ : Measure ℝ) (z : ℂ) :
    stieltjes μ z = MeasureTheory.resolventTransform μ z := by
  rw [stieltjes_apply, MeasureTheory.resolventTransform_apply]
  congr 1
  funext x
  rw [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap]

theorem stieltjes_eq_resolventTransform_fun (μ : Measure ℝ) :
    stieltjes μ = MeasureTheory.resolventTransform (A := ℂ) μ :=
  funext (stieltjes_eq_resolventTransform μ)

/-! ### Elementary half-plane estimates -/

/-- For `z` in the upper half-plane and real `x`, the denominator `x - z` is nonzero. -/
theorem stieltjesKernel_ne_zero (hz : 0 < z.im) (x : ℝ) : (x : ℂ) - z ≠ 0 := by
  intro h
  have him : ((x : ℂ) - z).im = 0 := by rw [h]; exact Complex.zero_im
  rw [Complex.sub_im, Complex.ofReal_im, zero_sub, neg_eq_zero] at him
  exact absurd him hz.ne'

/-- `Im z ≤ ‖x - z‖` for every real `x`. -/
theorem im_le_norm_ofReal_sub (hz : 0 ≤ z.im) (x : ℝ) : z.im ≤ ‖(x : ℂ) - z‖ := by
  have h := Complex.abs_im_le_norm ((x : ℂ) - z)
  rw [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg, abs_of_nonneg hz] at h
  exact h

/-- The uniform bound `‖(x - z)⁻¹‖ ≤ (Im z)⁻¹` on the upper half-plane. -/
theorem norm_stieltjesKernel_le (hz : 0 < z.im) (x : ℝ) :
    ‖((x : ℂ) - z)⁻¹‖ ≤ (z.im)⁻¹ := by
  rw [norm_inv]
  exact inv_anti₀ hz (im_le_norm_ofReal_sub hz.le x)

/-- The imaginary part of the integrand is `Im z / ‖x - z‖²`. -/
theorem im_stieltjesKernel (z : ℂ) (x : ℝ) :
    (((x : ℂ) - z)⁻¹).im = z.im / Complex.normSq ((x : ℂ) - z) := by
  rw [Complex.inv_im, Complex.sub_im, Complex.ofReal_im, zero_sub, neg_neg]

/-- Integrability of the integrand for a finite measure and `z` in the open
upper half-plane. -/
theorem integrable_stieltjesKernel (μ : Measure ℝ) [IsFiniteMeasure μ] (hz : 0 < z.im) :
    Integrable (fun x : ℝ => ((x : ℂ) - z)⁻¹) μ := by
  refine ⟨?_, ?_⟩
  · exact (Complex.measurable_ofReal.sub measurable_const).inv.aestronglyMeasurable
  · exact HasFiniteIntegral.of_bounded (C := (z.im)⁻¹)
      (Filter.Eventually.of_forall fun x => norm_stieltjesKernel_le hz x)



open MeasureTheory Complex

variable {μ : Measure ℝ} {z : ℂ}

/-! ### Positivity and the resolvent bound -/

/-- The imaginary part of the transform, written as an integral. -/
theorem im_stieltjes (μ : Measure ℝ) [IsFiniteMeasure μ] (hz : 0 < z.im) :
    (stieltjes μ z).im = ∫ x : ℝ, z.im / Complex.normSq ((x : ℂ) - z) ∂μ := by
  have h : ∫ x : ℝ, (((x : ℂ) - z)⁻¹).im ∂μ = (∫ x : ℝ, ((x : ℂ) - z)⁻¹ ∂μ).im :=
    integral_im (𝕜 := ℂ) (integrable_stieltjesKernel μ hz)
  rw [stieltjes_apply, ← h]
  congr 1
  funext x
  exact im_stieltjesKernel z x

/-- **Herglotz positivity.**  A nonzero finite measure has a Stieltjes
transform with strictly positive imaginary part on the upper half-plane. -/
theorem im_stieltjes_pos (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    (hz : 0 < z.im) : 0 < (stieltjes μ z).im := by
  have hpos : ∀ x : ℝ, 0 < z.im / Complex.normSq ((x : ℂ) - z) := fun x =>
    div_pos hz (Complex.normSq_pos.mpr (stieltjesKernel_ne_zero hz x))
  have hint : Integrable (fun x : ℝ => z.im / Complex.normSq ((x : ℂ) - z)) μ := by
    have h := (integrable_stieltjesKernel μ hz).im
    refine h.congr ?_
    filter_upwards with x using im_stieltjesKernel z x
  rw [im_stieltjes μ hz, integral_pos_iff_support_of_nonneg (fun x => (hpos x).le) hint]
  have hsupp : Function.support (fun x : ℝ => z.im / Complex.normSq ((x : ℂ) - z))
      = Set.univ := by
    ext x
    exact iff_of_true (hpos x).ne' (Set.mem_univ x)
  rw [hsupp]
  exact Measure.measure_univ_pos.mpr hμ

/-- **The resolvent bound.**  `‖m z‖ ≤ μ(ℝ) / Im z`. -/
theorem norm_stieltjes_le (μ : Measure ℝ) [IsFiniteMeasure μ] (hz : 0 < z.im) :
    ‖stieltjes μ z‖ ≤ μ.real Set.univ / z.im := by
  rw [stieltjes_apply, div_eq_inv_mul]
  exact norm_integral_le_of_norm_le_const
    (Filter.Eventually.of_forall fun x => norm_stieltjesKernel_le hz x)

/-! ### Separation from the real support -/

/-- The open upper half-plane misses the real axis, hence the (real) support of
any measure. -/
theorem upperHalfPlane_subset_compl_image (μ : Measure ℝ) :
    {w : ℂ | 0 < w.im} ⊆ (algebraMap ℝ ℂ '' μ.support)ᶜ := by
  intro w hw hmem
  obtain ⟨x, _, hx⟩ := hmem
  rw [Complex.coe_algebraMap] at hx
  have : w.im = 0 := by rw [← hx]; exact Complex.ofReal_im x
  exact absurd this (ne_of_gt hw)




open MeasureTheory

variable {μ : Measure ℝ}








open MeasureTheory



end AnisotropicLocalLaws.StieltjesTransform
