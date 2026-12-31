import AnisotropicLocalLaws.LinearStatistics.Rate

/-! # Helffer–Sjostrand estimates with separate derivative support

`gapCount_hs_rate_split` bounds a difference of measure integrals using transform
bounds on two real sets: the function's support and the support of its derivatives.
`gapCount_hs_rate_model_split` gives the same estimate for a centered eigenvalue sum
with the matrix normalization.
-/

open MeasureTheory Filter Set Topology
open scoped Matrix BigOperators
open AnisotropicLocalLaws.StieltjesTransform (stieltjes)
open AnisotropicLocalLaws.EmpiricalMeasure (empiricalMeasure)

namespace AnisotropicLocalLaws

section Rate
variable {s : ℂ → ℂ} {g : ℝ → ℝ} {η₀ L K a C : ℝ} {S : Set ℝ}
  {μ₁ μ₂ : Measure ℝ} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]

/-- The Helffer–Sjostrand estimate bounds the difference of two measure integrals
using transform control on the function's support at high heights and on its derivative
support down to η₀, together with a bound for the second measure's imaginary transform. -/
theorem gapCount_hs_rate_split (hs : ∀ z : ℂ, 0 < z.im → s z = stieltjes μ₁ z - stieltjes μ₂ z)
    (hg : ContDiff ℝ 2 g) (hgS : tsupport g ⊆ S) (hS : S ⊆ Icc (-L) L) (hL : 0 ≤ L)
    (hK0 : ∀ x, |g x| ≤ K) (hK1 : ∀ x, |deriv g x| ≤ K) (hK2 : ∀ x, |deriv (deriv g) x| ≤ K)
    (h0 : 0 < η₀) (h1 : η₀ ≤ 1) (ha0 : 0 ≤ a) (hC0 : 0 ≤ C)
    {T : Set ℝ} (zT1 : ∀ x, x ∉ T → deriv g x = 0)
    (zT2 : ∀ x, x ∉ T → deriv (deriv g) x = 0)
    (haHigh : ∀ x ∈ S, ∀ η ∈ Icc 1 2, ‖s ⟨x, η⟩‖ ≤ a / η)
    (ha : ∀ x ∈ T, ∀ η ∈ Icc η₀ 2, ‖s ⟨x, η⟩‖ ≤ a / η)
    (hC : ∀ x ∈ T, (stieltjes μ₂ ⟨x, η₀⟩).im ≤ C) :
    Real.pi * |∫ x, g x ∂μ₁ - ∫ x, g x ∂μ₂| ≤
      2 * L * K * (a * (4 + Real.log (1 / η₀)) + 2 * C * η₀ ^ 2) := by
  have hgs : HasCompactSupport g :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport g) (hgS.trans hS)
  have hK : 0 ≤ K := (abs_nonneg _).trans (hK0 0)
  have z0 : ∀ x, x ∉ S → g x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hgS h)
  have s1 : tsupport (deriv g) ⊆ S := (tsupport_deriv_subset (𝕜 := ℝ)).trans hgS
  have s2 : tsupport (deriv (deriv g)) ⊆ S := (tsupport_deriv_subset (𝕜 := ℝ)).trans s1
  have z1 : ∀ x, x ∉ S → deriv g x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (s1 h)
  have z2 : ∀ x, x ∉ S → deriv (deriv g) x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (s2 h)
  have hlog : 0 ≤ Real.log (1 / η₀) := Real.log_nonneg ((one_le_div h0).2 h1)
  have t1 : (∫ x : ℝ, ∫ η in (1 : ℝ)..2, (|g x| + η * |deriv g x|) * ‖s ⟨x, η⟩‖) ≤
      2 * L * (2 * K * a) := by
    refine integral_le_of_window hL (by positivity) hS (fun x => ?_) (fun x hx => ?_)
      fun x hx => ?_
    · refine intervalIntegral.integral_nonneg one_le_two fun η hη => ?_
      have : 0 ≤ η := zero_le_one.trans hη.1
      positivity
    · simp [z0 x hx, z1 x hx]
    · refine (le_abs_self _).trans ((intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun η => (|g x| + η * |deriv g x|) * ‖s ⟨x, η⟩‖) (C := 2 * K * a)
        fun η hη => ?_).trans (le_of_eq (by norm_num)))
      rw [uIoc_of_le one_le_two] at hη
      have hη0 : 0 < η := one_pos.trans hη.1
      have b1 := haHigh x hx η ⟨hη.1.le, hη.2⟩
      have b2 : |g x| + η * |deriv g x| ≤ 2 * K * η := by
        nlinarith [hK0 x, mul_le_mul_of_nonneg_left (hK1 x) hη0.le,
          mul_le_mul_of_nonneg_left hη.1.le hK]
      rw [Real.norm_of_nonneg (by positivity)]
      calc _ ≤ 2 * K * η * (a / η) := mul_le_mul b2 b1 (norm_nonneg _) (by positivity)
        _ = 2 * K * a := by field_simp
  have t2 : (∫ x : ℝ, ∫ η in (0 : ℝ)..η₀, η * |deriv (deriv g) x| * |(s ⟨x, η⟩).im|) ≤
      2 * L * (K * (2 * η₀ * C + a) * η₀) := by
    refine integral_le_of_window hL (by positivity) hS (fun x => ?_) (fun x hx => ?_)
      fun x hx => ?_
    · refine intervalIntegral.integral_nonneg h0.le fun η hη => ?_
      have : 0 ≤ η := hη.1
      positivity
    · simp [z2 x hx]
    · by_cases hxT : x ∈ T
      · exact by
          refine (le_abs_self _).trans ((intervalIntegral.norm_integral_le_of_norm_le_const
            (f := fun η => η * |deriv (deriv g) x| * |(s ⟨x, η⟩).im|)
            (C := K * (2 * η₀ * C + a)) fun η hη => ?_).trans
              (le_of_eq (by rw [sub_zero, abs_of_pos h0])))
          rw [uIoc_of_le h0.le] at hη
          have hη0 : 0 < η := hη.1
          have b1 := mul_abs_im_diff_le hs (x := x) hη.1 hη.2
          have b2 : η₀ * ‖s ⟨x, η₀⟩‖ ≤ a := by
            have := mul_le_mul_of_nonneg_left (ha x hxT η₀ ⟨le_rfl, h1.trans one_le_two⟩) h0.le
            rwa [mul_div_cancel₀ _ h0.ne'] at this
          have b3 : 2 * η₀ * (stieltjes μ₂ ⟨x, η₀⟩).im ≤ 2 * η₀ * C :=
            mul_le_mul_of_nonneg_left (hC x hxT) (by positivity)
          rw [Real.norm_of_nonneg (by positivity), mul_assoc, mul_left_comm]
          exact mul_le_mul (hK2 x) (by linarith) (by positivity) hK
      · simp only [zT2 x hxT, abs_zero, mul_zero, zero_mul, intervalIntegral.integral_zero]
        positivity
  have t3 : (∫ x : ℝ, |deriv g x| * (η₀ * ‖s ⟨x, η₀⟩‖ + ∫ η in η₀..1, ‖s ⟨x, η⟩‖)) ≤
      2 * L * (K * (a + a * Real.log (1 / η₀))) := by
    have i0 : ∀ x : ℝ, 0 ≤ ∫ η in η₀..1, ‖s ⟨x, η⟩‖ := fun x =>
      intervalIntegral.integral_nonneg h1 fun _ _ => norm_nonneg _
    refine integral_le_of_window hL (by positivity) hS (fun x => ?_) (fun x hx => ?_)
      fun x hx => ?_
    · exact mul_nonneg (abs_nonneg _) (add_nonneg (by positivity) (i0 x))
    · simp [z1 x hx]
    · by_cases hxT : x ∈ T
      · exact by
          have b2 : η₀ * ‖s ⟨x, η₀⟩‖ ≤ a := by
            have := mul_le_mul_of_nonneg_left (ha x hxT η₀ ⟨le_rfl, h1.trans one_le_two⟩) h0.le
            rwa [mul_div_cancel₀ _ h0.ne'] at this
          have b3 : ∫ η in η₀..1, ‖s ⟨x, η⟩‖ ≤ a * Real.log (1 / η₀) := by
            have hi : IntervalIntegrable (fun η => a * (1 / η)) volume η₀ 1 := by
              refine ContinuousOn.intervalIntegrable ?_
              rw [uIcc_of_le h1]
              exact continuousOn_const.mul (continuousOn_const.div continuousOn_id
                fun η hη => (h0.trans_le hη.1).ne')
            have := intervalIntegral.norm_integral_le_of_norm_le (f := fun η => ‖s ⟨x, η⟩‖) h1
              (Eventually.of_forall fun η hη => by
                rw [norm_norm, mul_one_div]
                exact ha x hxT η ⟨hη.1.le, hη.2.trans one_le_two⟩) hi
            rw [intervalIntegral.integral_const_mul, integral_one_div_of_pos h0 one_pos] at this
            exact (le_abs_self _).trans this
          exact mul_le_mul (hK1 x) (add_le_add b2 b3) (add_nonneg (by positivity) (i0 x)) hK
      · simp only [zT1 x hxT, abs_zero, zero_mul]
        positivity
  have hη1 : K * a * η₀ ≤ K * a := mul_le_of_le_one_right (by positivity) h1
  refine (hs_bound hs hg hgs h0 h1).trans ((add_le_add (add_le_add t1 t2) t3).trans ?_)
  have := mul_le_mul_of_nonneg_left hη1 (by positivity : (0 : ℝ) ≤ 2 * L)
  linarith

end Rate

section Model
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  [Nonempty p] [Nonempty n] {B : Matrix p p ℝ} {A : Matrix n n ℝ}

/-- The Helffer–Sjostrand estimate bounds a centered eigenvalue sum using averaged
transform control on the function's support at high heights and on its derivative support
down to η₀, with the displayed factor n from normalization. -/
theorem gapCount_hs_rate_model_split (hB : Bᵀ = B) (hA : Aᵀ = A) (Z : Matrix n p ℝ)
    (hH : (cx (B + Zᵀ * A * Z)).IsHermitian) {g : ℝ → ℝ} {η₀ L K a C : ℝ} {S : Set ℝ}
    (hg : ContDiff ℝ 2 g) (hgS : tsupport g ⊆ S) (hS : S ⊆ Icc (-L) L) (hL : 0 ≤ L)
    (hK0 : ∀ x, |g x| ≤ K) (hK1 : ∀ x, |deriv g x| ≤ K) (hK2 : ∀ x, |deriv (deriv g) x| ≤ K)
    (h0 : 0 < η₀) (h1 : η₀ ≤ 1) (ha0 : 0 ≤ a) (hC0 : 0 ≤ C)
    {T : Set ℝ} (zT1 : ∀ x, x ∉ T → deriv g x = 0)
    (zT2 : ∀ x, x ∉ T → deriv (deriv g) x = 0)
    (haHigh : ∀ x ∈ S, ∀ η ∈ Icc 1 2,
      ‖mn B A ⟨x, η⟩ Z - mdet B A ⟨x, η⟩‖ ≤ a / η)
    (ha : ∀ x ∈ T, ∀ η ∈ Icc η₀ 2, ‖mn B A ⟨x, η⟩ Z - mdet B A ⟨x, η⟩‖ ≤ a / η)
    (hC : ∀ x ∈ T, (mdet B A ⟨x, η₀⟩).im ≤ C) :
    Real.pi * |∑ j, g (hH.eigenvalues j) - Fintype.card p * ∫ x, g x ∂(detLaw B A)| ≤
      2 * L * K * Fintype.card n * (a * (4 + Real.log (1 / η₀)) + 2 * C * η₀ ^ 2) := by
  have := EmpiricalMeasure.isProbabilityMeasure_empiricalMeasure hH.eigenvalues
  have hp : (0 : ℝ) < Fintype.card p := by exact_mod_cast Fintype.card_pos
  have hn : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  set y : ℝ := (Fintype.card n : ℝ) / Fintype.card p with hy
  have hy0 : 0 < y := div_pos hn hp
  have hr := gapCount_hs_rate_split (s := fun z => (y : ℂ) * (mn B A z Z - mdet B A z)) (a := y * a)
    (C := y * C) (lss_transform_eq hB hA Z hH) hg hgS hS hL hK0 hK1 hK2 h0 h1
    (by positivity) (by positivity) zT1 zT2 (fun x hx η hη => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hy0.le, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (haHigh x hx η hη) hy0.le) (fun x hx η hη => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hy0.le, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (ha x hx η hη) hy0.le) (fun x hx => by
      have e := mdet_rep hB hA ⟨x, η₀⟩ h0
      have e2 := hC x hx
      rw [e, Complex.im_ofReal_mul] at e2
      have e3 := mul_le_mul_of_nonneg_left e2 hy0.le
      rwa [← mul_assoc, hy, div_mul_div_cancel₀ hp.ne', div_self hn.ne', one_mul] at e3)
  rw [integral_empiricalMeasure_real] at hr
  have e4 : ∑ j, g (hH.eigenvalues j) - Fintype.card p * ∫ x, g x ∂(detLaw B A) =
      Fintype.card p * ((Fintype.card p : ℝ)⁻¹ * ∑ j, g (hH.eigenvalues j) -
        ∫ x, g x ∂(detLaw B A)) := by
    rw [mul_sub, mul_inv_cancel_left₀ hp.ne']
  rw [e4, abs_mul, abs_of_pos hp, mul_left_comm]
  refine (mul_le_mul_of_nonneg_left hr hp.le).trans (le_of_eq ?_)
  rw [hy]
  field_simp

end Model

end AnisotropicLocalLaws
