import AnisotropicLocalLaws.Dyson.KernelBounds

/-! # Imaginary parts and uniqueness for the scalar Dyson equation

`im_cQA` and `im_pC` compute the imaginary parts of the two scalar transforms.
`dyson_unique` proves uniqueness among solutions with positive imaginary part.
`GlobalDysonExistence` states existence with a compactly supported Stieltjes representation.
The remaining results give positivity of the Stieltjes transform and nonzero denominators.
-/

open Set Filter Topology MeasureTheory

noncomputable section

namespace AnisotropicLocalLaws.Denominators

open AnisotropicLocalLaws.EdgeCoefficients AnisotropicLocalLaws.TraceFunctional AnisotropicLocalLaws.EdgeKernel AnisotropicLocalLaws.KernelBounds

/-! ### Imaginary parts and uniqueness -/

section Unique

variable {κ ι : Type*} [Fintype κ] [Fintype ι]

/-- A solution of the Dyson system at `z`: nonzero denominators and
`s = N⁻¹ ∑ (v_j - z - s₂)⁻¹` with `s₂ = -q_A(s)`. -/
def IsDysonSol (N : ℝ) (v : ι → ℝ) (d : κ → ℝ) (z s : ℂ) : Prop :=
  (∀ i, 1 + (d i : ℂ) * s ≠ 0) ∧ (∀ j, (v j : ℂ) - (z - cQA N d s) ≠ 0) ∧
    s = AnisotropicLocalLaws.EdgeBranch.pC N v (z - cQA N d s)

/-- `Im q_A(s) = -β̃(s) Im s`, `β̃(s) = N⁻¹ ∑ d_i²/|1 + d_i s|²`. -/
theorem im_cQA (N : ℝ) (d : κ → ℝ) {s : ℂ} (hp : ∀ i, 1 + (d i : ℂ) * s ≠ 0) :
    (cQA N d s).im = -((N⁻¹ * ∑ i, d i ^ 2 / ‖1 + (d i : ℂ) * s‖ ^ 2) * s.im) := by
  have ht : ∀ i, ((d i : ℂ) / (1 + (d i : ℂ) * s)).im
      = -(d i ^ 2 / ‖1 + (d i : ℂ) * s‖ ^ 2 * s.im) := by
    intro i
    rw [div_eq_mul_inv, Complex.im_ofReal_mul, Complex.inv_im, Complex.normSq_eq_norm_sq]
    simp only [Complex.add_im, Complex.one_im, zero_add, Complex.im_ofReal_mul]
    have hn : ‖1 + (d i : ℂ) * s‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hp i))
    field_simp
  unfold cQA
  rw [show ((N : ℂ))⁻¹ = ((N⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.im_ofReal_mul,
    Complex.im_sum, Finset.sum_congr rfl (fun i _ => ht i), Finset.sum_neg_distrib,
    ← Finset.sum_mul]
  ring

/-- `Im P_B(w) = α̃(w) Im w`, `α̃(w) = N⁻¹ ∑ 1/|v_j - w|²`. -/
theorem im_pC (N : ℝ) (v : ι → ℝ) (w : ℂ) :
    (AnisotropicLocalLaws.EdgeBranch.pC N v w).im
      = (N⁻¹ * ∑ j, 1 / ‖(v j : ℂ) - w‖ ^ 2) * w.im := by
  unfold AnisotropicLocalLaws.EdgeBranch.pC
  rw [show ((N : ℂ))⁻¹ = ((N⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.im_ofReal_mul,
    Complex.im_sum, mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.inv_im, Complex.normSq_eq_norm_sq]
  simp only [Complex.sub_im, Complex.ofReal_im, zero_sub]
  ring

/-- At an upper half-plane parameter, two Dyson solutions with positive imaginary
parts are equal. -/
theorem dyson_unique {N : ℝ} (hN : 0 < N) {v : ι → ℝ} {d : κ → ℝ} {z s s' : ℂ}
    (hz : 0 < z.im) (hs : IsDysonSol N v d z s) (hs' : IsDysonSol N v d z s')
    (him : 0 < s.im) (him' : 0 < s'.im) : s = s' := by
  obtain ⟨hp, hq, he⟩ := hs
  obtain ⟨hp', hq', he'⟩ := hs'
  set w := z - cQA N d s with hw
  set w' := z - cQA N d s' with hw'
  set a := N⁻¹ * ∑ j, 1 / ‖(v j : ℂ) - w‖ ^ 2 with ha
  set a' := N⁻¹ * ∑ j, 1 / ‖(v j : ℂ) - w'‖ ^ 2 with ha'
  set b := N⁻¹ * ∑ i, d i ^ 2 / ‖1 + (d i : ℂ) * s‖ ^ 2 with hb
  set b' := N⁻¹ * ∑ i, d i ^ 2 / ‖1 + (d i : ℂ) * s'‖ ^ 2 with hb'
  have ha0 : 0 ≤ a := by positivity
  have ha0' : 0 ≤ a' := by positivity
  have hb0 : 0 ≤ b := by positivity
  have hb0' : 0 ≤ b' := by positivity
  -- the identities
  have hwim : w.im = z.im + b * s.im := by
    rw [hw, Complex.sub_im, im_cQA N d hp]; ring
  have hwim' : w'.im = z.im + b' * s'.im := by
    rw [hw', Complex.sub_im, im_cQA N d hp']; ring
  have hsim : s.im = a * (z.im + b * s.im) := by
    conv_lhs => rw [he]
    rw [im_pC, ← hwim]
  have hsim' : s'.im = a' * (z.im + b' * s'.im) := by
    conv_lhs => rw [he']
    rw [im_pC, ← hwim']
  have hab : a * b < 1 := by
    have hapos : 0 < a := by
      by_contra h0
      have : a = 0 := le_antisymm (not_lt.mp h0) ha0
      rw [this, zero_mul] at hsim; linarith
    have : a * b * s.im < 1 * s.im := by nlinarith
    exact lt_of_mul_lt_mul_right this him.le
  have hab' : a' * b' < 1 := by
    have hapos : 0 < a' := by
      by_contra h0
      have : a' = 0 := le_antisymm (not_lt.mp h0) ha0'
      rw [this, zero_mul] at hsim'; linarith
    have : a' * b' * s'.im < 1 * s'.im := by nlinarith
    exact lt_of_mul_lt_mul_right this him'.le
  -- the difference
  set K := pKernel N v w w' with hK
  set L := (N : ℂ)⁻¹ * ∑ i, (d i : ℂ) ^ 2 / ((1 + (d i : ℂ) * s) * (1 + (d i : ℂ) * s'))
    with hL
  have hdiffw : w - w' = (s - s') * L := by
    rw [hw, hw', hL]
    unfold cQA
    rw [show z - (N : ℂ)⁻¹ * ∑ i, (d i : ℂ) / (1 + (d i : ℂ) * s)
        - (z - (N : ℂ)⁻¹ * ∑ i, (d i : ℂ) / (1 + (d i : ℂ) * s'))
        = (N : ℂ)⁻¹ * ∑ i, ((d i : ℂ) / (1 + (d i : ℂ) * s') - (d i : ℂ) / (1 + (d i : ℂ) * s))
        by rw [Finset.sum_sub_distrib]; ring]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := hp i
    have h2 := hp' i
    field_simp
    ring
  have hdiff : s - s' = (s - s') * (L * K) := by
    have e1 : s - s' = (w - w') * K := by
      rw [hK]
      have := pC_sub (N := N) hq hq'
      rw [← he, ← he'] at this
      exact this
    rw [hdiffw] at e1
    linear_combination e1
  -- Cauchy-Schwarz
  have hK2 : ‖K‖ ^ 2 ≤ a * a' := by
    rw [hK]; unfold pKernel
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN]
    have h1 : ‖∑ j, (((v j : ℂ) - w) * ((v j : ℂ) - w'))⁻¹‖
        ≤ ∑ j, (1 / ‖(v j : ℂ) - w‖) * (1 / ‖(v j : ℂ) - w'‖) := by
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [norm_inv, norm_mul]; field_simp
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j => 1 / ‖(v j : ℂ) - w‖) (fun j => 1 / ‖(v j : ℂ) - w'‖)
    have e1 : ∀ j, (1 / ‖(v j : ℂ) - w‖) ^ 2 = 1 / ‖(v j : ℂ) - w‖ ^ 2 := fun j => by ring
    have e2 : ∀ j, (1 / ‖(v j : ℂ) - w'‖) ^ 2 = 1 / ‖(v j : ℂ) - w'‖ ^ 2 := fun j => by ring
    simp only [e1, e2] at h2
    have hs0 : 0 ≤ ∑ j, (1 / ‖(v j : ℂ) - w‖) * (1 / ‖(v j : ℂ) - w'‖) := by positivity
    calc (N⁻¹ * ‖∑ j, (((v j : ℂ) - w) * ((v j : ℂ) - w'))⁻¹‖) ^ 2
        ≤ (N⁻¹ * ∑ j, (1 / ‖(v j : ℂ) - w‖) * (1 / ‖(v j : ℂ) - w'‖)) ^ 2 := by
          gcongr
      _ = N⁻¹ ^ 2 * (∑ j, (1 / ‖(v j : ℂ) - w‖) * (1 / ‖(v j : ℂ) - w'‖)) ^ 2 := by ring
      _ ≤ N⁻¹ ^ 2 * ((∑ j, 1 / ‖(v j : ℂ) - w‖ ^ 2) * ∑ j, 1 / ‖(v j : ℂ) - w'‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = a * a' := by rw [ha, ha']; ring
  have hL2 : ‖L‖ ^ 2 ≤ b * b' := by
    rw [hL, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN]
    have h1 : ‖∑ i, (d i : ℂ) ^ 2 / ((1 + (d i : ℂ) * s) * (1 + (d i : ℂ) * s'))‖
        ≤ ∑ i, (|d i| / ‖1 + (d i : ℂ) * s‖) * (|d i| / ‖1 + (d i : ℂ) * s'‖) := by
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]; ring
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i => |d i| / ‖1 + (d i : ℂ) * s‖) (fun i => |d i| / ‖1 + (d i : ℂ) * s'‖)
    have e1 : ∀ i, (|d i| / ‖1 + (d i : ℂ) * s‖) ^ 2 = d i ^ 2 / ‖1 + (d i : ℂ) * s‖ ^ 2 :=
      fun i => by rw [div_pow, sq_abs]
    have e2 : ∀ i, (|d i| / ‖1 + (d i : ℂ) * s'‖) ^ 2 = d i ^ 2 / ‖1 + (d i : ℂ) * s'‖ ^ 2 :=
      fun i => by rw [div_pow, sq_abs]
    simp only [e1, e2] at h2
    calc (N⁻¹ * ‖∑ i, (d i : ℂ) ^ 2 / ((1 + (d i : ℂ) * s) * (1 + (d i : ℂ) * s'))‖) ^ 2
        ≤ (N⁻¹ * ∑ i, (|d i| / ‖1 + (d i : ℂ) * s‖) * (|d i| / ‖1 + (d i : ℂ) * s'‖)) ^ 2 := by
          gcongr
      _ = N⁻¹ ^ 2 * (∑ i, (|d i| / ‖1 + (d i : ℂ) * s‖)
            * (|d i| / ‖1 + (d i : ℂ) * s'‖)) ^ 2 := by ring
      _ ≤ N⁻¹ ^ 2 * ((∑ i, d i ^ 2 / ‖1 + (d i : ℂ) * s‖ ^ 2)
            * ∑ i, d i ^ 2 / ‖1 + (d i : ℂ) * s'‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = b * b' := by rw [hb, hb']; ring
  have hLK : ‖L * K‖ < 1 := by
    have h1 : ‖L * K‖ ^ 2 ≤ (a * b) * (a' * b') := by
      rw [norm_mul, mul_pow]
      calc ‖L‖ ^ 2 * ‖K‖ ^ 2 ≤ (b * b') * (a * a') :=
            mul_le_mul hL2 hK2 (by positivity) (by positivity)
        _ = (a * b) * (a' * b') := by ring
    have h2 : (a * b) * (a' * b') < 1 := by
      have := mul_lt_mul'' hab hab' (by positivity) (by positivity)
      linarith
    nlinarith [norm_nonneg (L * K)]
  have h0 : (s - s') * (1 - L * K) = 0 := by linear_combination hdiff
  rcases mul_eq_zero.mp h0 with h | h
  · exact sub_eq_zero.mp h
  · exfalso
    have : L * K = 1 := (sub_eq_zero.mp h).symm
    rw [this, norm_one] at hLK
    exact lt_irrefl _ hLK

end Unique

/-! ### Stieltjes representations and denominators -/

section Reduce

variable {κ ι : Type*} [Fintype κ] [Fintype ι]

/-- The Silverstein–Bai existence property: the scalar equation has a solution on the
upper half-plane represented as `(p/N)` times a compactly supported probability transform. -/
def GlobalDysonExistence (N : ℝ) (v : ι → ℝ) (d : κ → ℝ) : Prop :=
  ∃ (s1 : ℂ → ℂ) (μ : Measure ℝ) (R : ℝ), IsProbabilityMeasure μ ∧ μ (Icc (-R) R)ᶜ = 0 ∧
    ∀ z : ℂ, 0 < z.im →
      s1 z = AnisotropicLocalLaws.EdgeBranch.pC N v (z - cQA N d (s1 z)) ∧
      s1 z = (((Fintype.card ι : ℝ) / N : ℝ) : ℂ) * stieltjes μ z

/-- `Im S_μ > 0` on `ℂ⁺` for a compactly supported probability measure. -/
theorem stieltjes_im_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] {R : ℝ}
    (hsupp : μ (Icc (-R) R)ᶜ = 0) {z : ℂ} (hz : 0 < z.im) : 0 < (stieltjes μ z).im :=
  lt_of_lt_of_le (by positivity) (stieltjes_im_lower μ hsupp hz)

omit [Fintype ι] in
/-- Positive imaginary parts of z and s imply nonzero Dyson denominators. -/
theorem denominators_of_im {N : ℝ} (hN : 0 < N) (v : ι → ℝ) (d : κ → ℝ) {z s : ℂ}
    (hz : 0 < z.im) (hs : 0 < s.im) :
    (∀ i, 1 + (d i : ℂ) * s ≠ 0) ∧ (∀ j, (v j : ℂ) - (z - cQA N d s) ≠ 0) := by
  have hp : ∀ i, 1 + (d i : ℂ) * s ≠ 0 := by
    intro i h0
    by_cases hd : d i = 0
    · rw [hd] at h0; simp at h0
    · have := congrArg Complex.im h0
      simp only [Complex.add_im, Complex.one_im, zero_add, Complex.im_ofReal_mul,
        Complex.zero_im, mul_eq_zero] at this
      rcases this with h | h
      · exact hd h
      · linarith
  refine ⟨hp, fun j h0 => ?_⟩
  have := congrArg Complex.im h0
  rw [Complex.sub_im, Complex.sub_im, im_cQA N d hp, Complex.ofReal_im, Complex.zero_im] at this
  have hb : 0 ≤ (N⁻¹ * ∑ i, d i ^ 2 / ‖1 + (d i : ℂ) * s‖ ^ 2) * s.im := by positivity
  linarith

variable [Nonempty κ] [Nonempty ι] [DecidableEq ι]
  {τ N sStar ρ ωStar EStar : ℝ} {d : κ → ℝ} {v : ι → ℝ} {hB : ℂ → ℂ}

end Reduce

end AnisotropicLocalLaws.Denominators
