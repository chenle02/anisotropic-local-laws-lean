import AnisotropicLocalLaws.Dyson.EdgeKernel

/-! # A lower imaginary-part bound for Stieltjes transforms

`stieltjes` defines the integral of (t - z)⁻¹ against a real measure.
`im_kernel` computes the imaginary part of its integrand.
`stieltjes_im_lower` bounds the imaginary part below for a probability measure
supported in a bounded interval, as an estimate for a Herglotz–Nevanlinna transform.
-/

open Set Filter Topology MeasureTheory ComplexConjugate

noncomputable section

namespace AnisotropicLocalLaws.KernelBounds

open AnisotropicLocalLaws.EdgeCoefficients AnisotropicLocalLaws.TraceFunctional AnisotropicLocalLaws.EdgeKernel

/-! ### Stieltjes transform and imaginary part -/

/-- The Stieltjes transform `S_μ(z) = ∫ (t - z)⁻¹ dμ(t)`. -/
def stieltjes (μ : Measure ℝ) (z : ℂ) : ℂ := ∫ t, ((t : ℂ) - z)⁻¹ ∂μ

theorem im_kernel (t x η : ℝ) :
    (((t : ℂ) - ((x : ℂ) + (η : ℂ) * Complex.I))⁻¹).im = η / ((t - x) ^ 2 + η ^ 2) := by
  rw [Complex.inv_im, Complex.normSq_apply]
  simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.ofReal_re, Complex.I_im, Complex.I_re, Complex.sub_re, Complex.add_re,
    Complex.mul_re]
  ring_nf

/-- **The lower imaginary bound of a Stieltjes transform**: for a probability
measure supported in `[-R, R]`, `Im S_μ(E + iη) ≥ η/((R + |E|)² + η²)`. -/
theorem stieltjes_im_lower (μ : Measure ℝ) [IsProbabilityMeasure μ] {R : ℝ}
    (hsupp : μ (Icc (-R) R)ᶜ = 0) {z : ℂ} (hz : 0 < z.im) :
    z.im / ((R + |z.re|) ^ 2 + z.im ^ 2) ≤ (stieltjes μ z).im := by
  have hzeq : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
  have hker : ∀ t : ℝ, (((t : ℂ) - z)⁻¹).im = z.im / ((t - z.re) ^ 2 + z.im ^ 2) := by
    intro t; conv_lhs => rw [hzeq]
    exact im_kernel t z.re z.im
  have hbd : ∀ t : ℝ, ‖((t : ℂ) - z)⁻¹‖ ≤ z.im⁻¹ := by
    intro t
    rw [norm_inv]
    refine inv_anti₀ hz ?_
    have := Complex.abs_im_le_norm ((t : ℂ) - z)
    simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg] at this
    rwa [abs_of_pos hz] at this
  have hmeas : AEStronglyMeasurable (fun t : ℝ => ((t : ℂ) - z)⁻¹) μ := by
    refine (Continuous.aestronglyMeasurable ?_)
    refine Continuous.inv₀ (Complex.continuous_ofReal.sub continuous_const) fun t h0 => ?_
    have := congrArg Complex.im h0; simp at this; linarith
  have hint : Integrable (fun t : ℝ => ((t : ℂ) - z)⁻¹) μ :=
    (integrable_const (z.im⁻¹)).mono' hmeas (Eventually.of_forall hbd)
  have him := integral_im hint
  simp only [RCLike.im_to_complex] at him
  rw [stieltjes, ← him]
  have hae : ∀ᵐ t : ℝ ∂μ, z.im / ((R + |z.re|) ^ 2 + z.im ^ 2) ≤ (((t : ℂ) - z)⁻¹).im := by
    have : ∀ᵐ t : ℝ ∂μ, t ∈ Icc (-R) R := by
      exact ae_iff.mpr hsupp
    filter_upwards [this] with t ht
    rw [hker]
    refine div_le_div_of_nonneg_left hz.le (by positivity) ?_
    have h1 : |t - z.re| ≤ R + |z.re| := by
      have := abs_sub t z.re
      have h2 : |t| ≤ R := abs_le.mpr ⟨ht.1, ht.2⟩
      linarith
    have h3 : (t - z.re) ^ 2 ≤ (R + |z.re|) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    linarith
  have hint2 : Integrable (fun t : ℝ => (((t : ℂ) - z)⁻¹).im) μ := hint.im
  have := integral_mono_ae (integrable_const _) hint2 hae
  simpa using this

end AnisotropicLocalLaws.KernelBounds
