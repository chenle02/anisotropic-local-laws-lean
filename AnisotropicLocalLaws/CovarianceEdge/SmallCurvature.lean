import Mathlib

/-! # A second zero under negative curvature

`ky_quadratic_upper` bounds a function by a quadratic when its second derivative
is bounded above by a negative constant.
`ky_second_zero_right` finds a second zero within `3s/c` for positive initial slope `s`.
-/

open Set Metric Filter
open scoped Topology

namespace AnisotropicLocalLaws

theorem ky_quadratic_upper {f f₁ f₂ : ℝ → ℝ} {r c s : ℝ}
    (hr : 0 ≤ r) (hzero : f 0 = 0) (hone : f₁ 0 = s)
    (hd : ∀ t ∈ Icc 0 r, HasDerivAt f (f₁ t) t)
    (hd₁ : ∀ t ∈ Icc 0 r, HasDerivAt f₁ (f₂ t) t)
    (hneg : ∀ t ∈ Icc 0 r, f₂ t ≤ -c) :
    ∀ t ∈ Icc 0 r, f t ≤ s * t - c / 2 * t ^ 2 := by
  have hzero_mem : (0 : ℝ) ∈ Icc 0 r := ⟨le_rfl, hr⟩
  have hbound : ∀ t ∈ Icc 0 r, f₁ t ≤ s - c * t := by
    intro t ht
    have hb := (convex_Icc (0 : ℝ) r).image_sub_le_mul_sub_of_deriv_le
      (fun u hu => (hd₁ u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hd₁ u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => by rw [(hd₁ u (interior_subset hu)).deriv]; exact hneg u (interior_subset hu))
      0 hzero_mem t ht ht.1
    rw [hone] at hb
    linarith
  let g : ℝ → ℝ := fun t => f t - s * t + c / 2 * t ^ 2
  have hg : ∀ t ∈ Icc 0 r, HasDerivAt g (f₁ t - s + c * t) t := by
    intro t ht
    refine (((hd t ht).sub ((hasDerivAt_id t).const_mul s)).add
      (((hasDerivAt_id t).pow 2).const_mul (c / 2))).congr_deriv ?_
    dsimp
    ring
  intro t ht
  have hb := (convex_Icc (0 : ℝ) r).image_sub_le_mul_sub_of_deriv_le
    (fun u hu => (hg u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hg u (interior_subset hu)).differentiableAt.differentiableWithinAt)
    (C := 0) (fun u hu => by
      rw [(hg u (interior_subset hu)).deriv]
      linarith [hbound u (interior_subset hu)]) 0 hzero_mem t ht ht.1
  dsimp [g] at hb
  rw [hzero] at hb
  nlinarith

/-- A function vanishing at zero with positive slope `s` and second derivative
at most `-c < 0` has a second zero in `(0, 3s/c]` if that interval is available. -/
theorem ky_second_zero_right {f f₁ f₂ : ℝ → ℝ} {r c s : ℝ}
    (hr : 0 < r) (hc : 0 < c) (hs : 0 < s) (hsmall : 3 * s / c ≤ r)
    (hzero : f 0 = 0) (hone : f₁ 0 = s)
    (hd : ∀ t ∈ Icc 0 r, HasDerivAt f (f₁ t) t)
    (hd₁ : ∀ t ∈ Icc 0 r, HasDerivAt f₁ (f₂ t) t)
    (hneg : ∀ t ∈ Icc 0 r, f₂ t ≤ -c) :
    ∃ t ∈ Ioc 0 (3 * s / c), f t = 0 := by
  let b := 3 * s / c
  have hb : 0 < b := by dsimp [b]; positivity
  have hbmem : b ∈ Icc 0 r := ⟨hb.le, hsmall⟩
  have hct : c * b = 3 * s := by dsimp [b]; field_simp
  have hfneg : f b < 0 := by
    have hu := ky_quadratic_upper hr.le hzero hone hd hd₁ hneg b hbmem
    nlinarith [mul_pos hs hb]
  have hzero_mem : (0 : ℝ) ∈ Icc 0 r := ⟨le_rfl, hr.le⟩
  have hv : ∀ᶠ t in 𝓝 (0 : ℝ), s / 2 < f₁ t :=
    (hd₁ 0 hzero_mem).continuousAt.tendsto.eventually_const_lt (by rw [hone]; linarith)
  obtain ⟨δ, hδ, hδball⟩ := Metric.mem_nhds_iff.mp hv
  let a := min (b / 2) (δ / 2)
  have ha : 0 < a := lt_min (half_pos hb) (half_pos hδ)
  have hab : a < b := (min_le_left _ _).trans_lt (half_lt_self hb)
  have hamem : a ∈ Icc 0 r := ⟨ha.le, hab.le.trans hsmall⟩
  have hapos : 0 < f a := by
    have hbder : ∀ t ∈ Icc 0 a, s / 2 ≤ deriv f t := by
      intro t ht
      have htr : t ∈ Icc 0 r := ⟨ht.1, ht.2.trans hamem.2⟩
      rw [(hd t htr).deriv]
      apply le_of_lt
      apply hδball
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact ht.2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ))
    have hle := (convex_Icc (0 : ℝ) a).mul_sub_le_image_sub_of_le_deriv
      (fun t ht => (hd t ⟨ht.1, ht.2.trans hamem.2⟩).continuousAt.continuousWithinAt)
      (fun t ht => (hd t ⟨(interior_subset ht).1,
        (interior_subset ht).2.trans hamem.2⟩).differentiableAt.differentiableWithinAt)
      (fun t ht => hbder t (interior_subset ht))
      0 ⟨le_rfl, ha.le⟩ a ⟨ha.le, le_rfl⟩ ha.le
    rw [hzero] at hle
    nlinarith [mul_pos (half_pos hs) ha]
  have hcont : ContinuousOn f (Icc a b) := fun t ht =>
    (hd t ⟨ha.le.trans ht.1, ht.2.trans hsmall⟩).continuousAt.continuousWithinAt
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc' hab.le hcont ⟨hfneg.le, hapos.le⟩
  exact ⟨t, ⟨ha.trans_le ht.1, ht.2⟩, he⟩

end AnisotropicLocalLaws
