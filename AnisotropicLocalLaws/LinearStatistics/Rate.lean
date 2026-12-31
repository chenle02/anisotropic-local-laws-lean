import AnisotropicLocalLaws.Stieltjes.HelfferSjostrandBound

/-! # Quantitative Helffer–Sjostrand bounds

`mul_abs_im_diff_le` bounds a difference of imaginary Stieltjes transforms at small heights.
`hs_rate` gives an integral error bound from transform estimates for smooth compactly
supported functions. `lss_transform_eq` identifies the empirical transform difference.
`hs_rate_model` gives the resulting estimate for a centered eigenvalue sum.
-/

open MeasureTheory Filter Set Topology
open scoped Matrix BigOperators
open AnisotropicLocalLaws.StieltjesTransform (stieltjes)
open AnisotropicLocalLaws.EmpiricalMeasure (empiricalMeasure)

namespace AnisotropicLocalLaws

/-- A nonnegative function that is `≤ c` on `S ⊆ [-L, L]` and `0` off `S` has integral `≤ 2Lc`. -/
theorem integral_le_of_window {f : ℝ → ℝ} {S : Set ℝ} {L c : ℝ} (hL : 0 ≤ L) (hc : 0 ≤ c)
    (hS : S ⊆ Icc (-L) L) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, x ∉ S → f x = 0)
    (h2 : ∀ x ∈ S, f x ≤ c) : ∫ x, f x ≤ 2 * L * c := by
  have hi : Integrable ((Icc (-L) L).indicator fun _ => c) :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
  refine (integral_mono_of_nonneg (Eventually.of_forall h0) hi
    (Eventually.of_forall fun x => ?_)).trans (le_of_eq ?_)
  · by_cases hx : x ∈ S
    · simp only [indicator_of_mem (hS hx)]
      exact h2 x hx
    · simp only [h1 x hx]
      exact indicator_nonneg (fun _ _ => hc) x
  · rw [integral_indicator measurableSet_Icc, setIntegral_const,
      Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
    ring

section Rate
variable {s : ℂ → ℂ} {g : ℝ → ℝ} {η₀ L K a C : ℝ} {S : Set ℝ}
  {μ₁ μ₂ : Measure ℝ} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]

/-- For a difference s of Stieltjes transforms and `0 < η ≤ η₀`,
`η |Im s(x + iη)| ≤ 2η₀ Im S₂(x + iη₀) + η₀ |s(x + iη₀)|`. -/
theorem mul_abs_im_diff_le (hs : ∀ z : ℂ, 0 < z.im → s z = stieltjes μ₁ z - stieltjes μ₂ z)
    {x η : ℝ} (hη : 0 < η) (hη0 : η ≤ η₀) :
    η * |(s ⟨x, η⟩).im| ≤ 2 * η₀ * (stieltjes μ₂ ⟨x, η₀⟩).im + η₀ * ‖s ⟨x, η₀⟩‖ := by
  have h0 : 0 < η₀ := hη.trans_le hη0
  have m1 := mul_im_stieltjes_le μ₁ (z := ⟨x, η⟩) (z' := ⟨x, η₀⟩) rfl hη hη0
  have m2 := mul_im_stieltjes_le μ₂ (z := ⟨x, η⟩) (z' := ⟨x, η₀⟩) rfl hη hη0
  have p1 := stieltjes_im_nonneg μ₁ (z := ⟨x, η⟩) hη
  have p2 := stieltjes_im_nonneg μ₂ (z := ⟨x, η⟩) hη
  have e0 : (stieltjes μ₁ ⟨x, η₀⟩).im = (s ⟨x, η₀⟩).im + (stieltjes μ₂ ⟨x, η₀⟩).im := by
    rw [hs ⟨x, η₀⟩ h0, Complex.sub_im, sub_add_cancel]
  have e1 : |(s ⟨x, η⟩).im| ≤ (stieltjes μ₁ ⟨x, η⟩).im + (stieltjes μ₂ ⟨x, η⟩).im := by
    rw [hs ⟨x, η⟩ hη, Complex.sub_im]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have e2 := mul_le_mul_of_nonneg_left (Complex.im_le_norm (s ⟨x, η₀⟩)) h0.le
  have e3 := mul_le_mul_of_nonneg_left e1 hη.le
  simp only at m1 m2
  rw [e0] at m1
  linarith

/-- Smoothness, compact support, bounds on two derivatives, and the stated transform
bounds give `π |∫g dμ₁ - ∫g dμ₂| ≤ 2LK (a (4 + log(1/η₀)) + 2Cη₀²)`. -/
theorem hs_rate (hs : ∀ z : ℂ, 0 < z.im → s z = stieltjes μ₁ z - stieltjes μ₂ z)
    (hg : ContDiff ℝ 2 g) (hgS : tsupport g ⊆ S) (hS : S ⊆ Icc (-L) L) (hL : 0 ≤ L)
    (hK0 : ∀ x, |g x| ≤ K) (hK1 : ∀ x, |deriv g x| ≤ K) (hK2 : ∀ x, |deriv (deriv g) x| ≤ K)
    (h0 : 0 < η₀) (h1 : η₀ ≤ 1) (ha0 : 0 ≤ a) (hC0 : 0 ≤ C)
    (ha : ∀ x ∈ S, ∀ η ∈ Icc η₀ 2, ‖s ⟨x, η⟩‖ ≤ a / η)
    (hC : ∀ x ∈ S, (stieltjes μ₂ ⟨x, η₀⟩).im ≤ C) :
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
      have b1 := ha x hx η ⟨h1.trans hη.1.le, hη.2⟩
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
    · refine (le_abs_self _).trans ((intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun η => η * |deriv (deriv g) x| * |(s ⟨x, η⟩).im|)
        (C := K * (2 * η₀ * C + a)) fun η hη => ?_).trans
          (le_of_eq (by rw [sub_zero, abs_of_pos h0])))
      rw [uIoc_of_le h0.le] at hη
      have hη0 : 0 < η := hη.1
      have b1 := mul_abs_im_diff_le hs (x := x) hη.1 hη.2
      have b2 : η₀ * ‖s ⟨x, η₀⟩‖ ≤ a := by
        have := mul_le_mul_of_nonneg_left (ha x hx η₀ ⟨le_rfl, h1.trans one_le_two⟩) h0.le
        rwa [mul_div_cancel₀ _ h0.ne'] at this
      have b3 : 2 * η₀ * (stieltjes μ₂ ⟨x, η₀⟩).im ≤ 2 * η₀ * C :=
        mul_le_mul_of_nonneg_left (hC x hx) (by positivity)
      rw [Real.norm_of_nonneg (by positivity), mul_assoc, mul_left_comm]
      exact mul_le_mul (hK2 x) (by linarith) (by positivity) hK
  have t3 : (∫ x : ℝ, |deriv g x| * (η₀ * ‖s ⟨x, η₀⟩‖ + ∫ η in η₀..1, ‖s ⟨x, η⟩‖)) ≤
      2 * L * (K * (a + a * Real.log (1 / η₀))) := by
    have i0 : ∀ x : ℝ, 0 ≤ ∫ η in η₀..1, ‖s ⟨x, η⟩‖ := fun x =>
      intervalIntegral.integral_nonneg h1 fun _ _ => norm_nonneg _
    refine integral_le_of_window hL (by positivity) hS (fun x => ?_) (fun x hx => ?_)
      fun x hx => ?_
    · exact mul_nonneg (abs_nonneg _) (add_nonneg (by positivity) (i0 x))
    · simp [z1 x hx]
    · have b2 : η₀ * ‖s ⟨x, η₀⟩‖ ≤ a := by
        have := mul_le_mul_of_nonneg_left (ha x hx η₀ ⟨le_rfl, h1.trans one_le_two⟩) h0.le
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
            exact ha x hx η ⟨hη.1.le, hη.2.trans one_le_two⟩) hi
        rw [intervalIntegral.integral_const_mul, integral_one_div_of_pos h0 one_pos] at this
        exact (le_abs_self _).trans this
      exact mul_le_mul (hK1 x) (add_le_add b2 b3) (add_nonneg (by positivity) (i0 x)) hK
  have hη1 : K * a * η₀ ≤ K * a := mul_le_of_le_one_right (by positivity) h1
  refine (hs_bound hs hg hgs h0 h1).trans ((add_le_add (add_le_add t1 t2) t3).trans ?_)
  have := mul_le_mul_of_nonneg_left hη1 (by positivity : (0 : ℝ) ≤ 2 * L)
  linarith

end Rate

section Model
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  [Nonempty p] [Nonempty n] {B : Matrix p p ℝ} {A : Matrix n n ℝ}

omit [DecidableEq p] [Nonempty p] in
/-- `∫ g dμ_v = p⁻¹ ∑ g(v_j)` for a real function `g`. -/
theorem integral_empiricalMeasure_real (v : p → ℝ) (g : ℝ → ℝ) :
    ∫ x, g x ∂(empiricalMeasure v) = (Fintype.card p : ℝ)⁻¹ * ∑ j, g (v j) := by
  have h := EmpiricalMeasure.integral_empiricalMeasure v fun x => (g x : ℂ)
  rw [integral_complex_ofReal, Complex.real_smul] at h
  exact_mod_cast h

/-- `(n/p)(mₙ - m)` is the difference of empirical and deterministic Stieltjes transforms. -/
theorem lss_transform_eq (hB : Bᵀ = B) (hA : Aᵀ = A) (Z : Matrix n p ℝ)
    (hH : (cx (B + Zᵀ * A * Z)).IsHermitian) (z : ℂ) (hz : 0 < z.im) :
    (((Fintype.card n : ℝ) / Fintype.card p : ℝ) : ℂ) * (mn B A z Z - mdet B A z) =
      stieltjes (empiricalMeasure hH.eigenvalues) z - stieltjes (detLaw B A) z := by
  have h1 : (Fintype.card p : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h2 : (Fintype.card n : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [mn_eq_stieltjes hB hA Z hH z hz, mdet_rep hB hA z hz]
  push_cast
  field_simp

/-- Smoothness, compact support, derivative bounds, and the stated averaged transform
bounds give `π |∑g(λ_j) - p∫g dF| ≤ 2LK n (a (4 + log(1/η₀)) + 2Cη₀²)`. -/
theorem hs_rate_model (hB : Bᵀ = B) (hA : Aᵀ = A) (Z : Matrix n p ℝ)
    (hH : (cx (B + Zᵀ * A * Z)).IsHermitian) {g : ℝ → ℝ} {η₀ L K a C : ℝ} {S : Set ℝ}
    (hg : ContDiff ℝ 2 g) (hgS : tsupport g ⊆ S) (hS : S ⊆ Icc (-L) L) (hL : 0 ≤ L)
    (hK0 : ∀ x, |g x| ≤ K) (hK1 : ∀ x, |deriv g x| ≤ K) (hK2 : ∀ x, |deriv (deriv g) x| ≤ K)
    (h0 : 0 < η₀) (h1 : η₀ ≤ 1) (ha0 : 0 ≤ a) (hC0 : 0 ≤ C)
    (ha : ∀ x ∈ S, ∀ η ∈ Icc η₀ 2, ‖mn B A ⟨x, η⟩ Z - mdet B A ⟨x, η⟩‖ ≤ a / η)
    (hC : ∀ x ∈ S, (mdet B A ⟨x, η₀⟩).im ≤ C) :
    Real.pi * |∑ j, g (hH.eigenvalues j) - Fintype.card p * ∫ x, g x ∂(detLaw B A)| ≤
      2 * L * K * Fintype.card n * (a * (4 + Real.log (1 / η₀)) + 2 * C * η₀ ^ 2) := by
  have := EmpiricalMeasure.isProbabilityMeasure_empiricalMeasure hH.eigenvalues
  have hp : (0 : ℝ) < Fintype.card p := by exact_mod_cast Fintype.card_pos
  have hn : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  set y : ℝ := (Fintype.card n : ℝ) / Fintype.card p with hy
  have hy0 : 0 < y := div_pos hn hp
  have hr := hs_rate (s := fun z => (y : ℂ) * (mn B A z Z - mdet B A z)) (a := y * a)
    (C := y * C) (lss_transform_eq hB hA Z hH) hg hgS hS hL hK0 hK1 hK2 h0 h1
    (by positivity) (by positivity) (fun x hx η hη => by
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
