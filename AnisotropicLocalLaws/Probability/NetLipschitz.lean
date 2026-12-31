import AnisotropicLocalLaws.Probability.NetArguments

/-! # Lipschitz bounds from a Stieltjes representation

`norm_sub_le_of_stieltjes` bounds differences of a scaled probability Stieltjes transform.
`mdet_lip_of_rep` applies this estimate to the deterministic transform under
an eventual aspect-ratio bound and a probability-measure representation.
-/

open MeasureTheory Filter
open AnisotropicLocalLaws.StieltjesTransform (stieltjes)

namespace AnisotropicLocalLaws

/-- `|f(z) - f(z')| ≤ y |z - z'|/(Im z Im z')` for `f = y ∫ (t - ·)⁻¹ dF`, `F` a probability
measure, `y ≥ 0`, and any two points of the upper half plane. -/
theorem norm_sub_le_of_stieltjes {F : Measure ℝ} [IsProbabilityMeasure F] {f : ℂ → ℂ} {y : ℝ}
    (hy : 0 ≤ y) (hf : ∀ w : ℂ, 0 < w.im → f w = (y : ℂ) * stieltjes F w) {z z' : ℂ}
    (hz : 0 < z.im) (hz' : 0 < z'.im) :
    ‖f z - f z'‖ ≤ y * (‖z - z'‖ * (z.im⁻¹ * z'.im⁻¹)) := by
  have h := TraceDifference.stieltjes_sub_norm_le F hz hz'
  rw [probReal_univ, mul_one] at h
  rw [hf z hz, hf z' hz', ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hy]
  exact mul_le_mul_of_nonneg_left h hy

/-- An eventual probability Stieltjes representation of `mdet` with mass `p/n`
and an eventual bound `p ≤ K n` imply the upper-half-plane Lipschitz bound
`‖m(z) - m(z′)‖ ≤ K ‖z - z′‖/(Im z Im z′)` at sufficiently large sizes. -/
theorem mdet_lip_of_rep {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
    {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {K : ℝ} (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ K * n)
    (F : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (F n)]
    (hrep : ∀ᶠ n : ℕ in atTop, ∀ w : ℂ, 0 < w.im → mdet (B n) (A n) w =
      (((Fintype.card (Fin (p n)) : ℝ) / Fintype.card (Fin n) : ℝ) : ℂ) * stieltjes (F n) w) :
    ∀ᶠ n : ℕ in atTop, ∀ z z' : ℂ, 0 < z.im → 0 < z'.im →
      ‖mdet (B n) (A n) z - mdet (B n) (A n) z'‖ ≤ K * (‖z - z'‖ * (z.im⁻¹ * z'.im⁻¹)) := by
  filter_upwards [hp, hrep, eventually_natCast_pos] with n h1 h2 h0 z z' hz hz'
  refine (norm_sub_le_of_stieltjes (by positivity) h2 hz hz').trans ?_
  rw [Fintype.card_fin, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ h0).mpr h1) (by positivity)

end AnisotropicLocalLaws
