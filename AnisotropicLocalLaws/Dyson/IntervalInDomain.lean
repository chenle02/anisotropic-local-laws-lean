import AnisotropicLocalLaws.Dyson.AdmissibleParameter

/-! # Resolvent bounds on admissible real intervals

`pbTrace_growth` gives a lower growth bound for the real trace transform on a spectral gap.
`one_add_lower` bounds self-energy denominators when they stay nonzero on an interval.
`interval_in_D_cx` and `interval_in_D` use an interval in the admissible domain
to bound the two inverse matrix norms at its center.
-/

open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

open TraceFunctional (pbTrace)

section Scalar
variable {ι : Type*} [Fintype ι] {N : ℝ} {v : ι → ℝ} {h0 δ V : ℝ}

/-- On a spectral gap of radius δ centered at h₀, the trace transform grows by at
least `y (t - s) / (V + |h₀| + δ)²`, where `y = p/N` and `|v_j| ≤ V`. -/
theorem pbTrace_growth (hN : 0 < N) (hδ : 0 < δ) (hgap : ∀ j, δ ≤ |v j - h0|)
    (hV : ∀ j, |v j| ≤ V) {s t : ℝ} (hs : |s - h0| < δ) (ht : |t - h0| < δ) (hst : s ≤ t) :
    (Fintype.card ι : ℝ) / N / (V + |h0| + δ) ^ 2 * (t - s) ≤ pbTrace N v t - pbTrace N v s := by
  have key : ∀ j, (t - s) / (V + |h0| + δ) ^ 2 ≤ (v j - t)⁻¹ - (v j - s)⁻¹ := by
    intro j
    have h1 := hgap j
    have h2 := hV j
    have h3 := le_abs_self h0
    have h4 := neg_abs_le h0
    rw [abs_lt] at hs ht
    have h5 := abs_le.mp h2
    have hpos : 0 < (v j - t) * (v j - s) ∧ (v j - t) * (v j - s) ≤ (V + |h0| + δ) ^ 2 := by
      rcases le_abs.mp h1 with h | h
      · have a1 : 0 < v j - t := by linarith
        have a2 : 0 < v j - s := by linarith
        refine ⟨mul_pos a1 a2, ?_⟩
        rw [sq]
        exact mul_le_mul (by linarith) (by linarith) a2.le (by linarith)
      · have a1 : 0 < t - v j := by linarith
        have a2 : 0 < s - v j := by linarith
        have e : (v j - t) * (v j - s) = (t - v j) * (s - v j) := by ring
        rw [e]
        refine ⟨mul_pos a1 a2, ?_⟩
        rw [sq]
        exact mul_le_mul (by linarith) (by linarith) a2.le (by linarith)
    have n1 : v j - t ≠ 0 := left_ne_zero_of_mul hpos.1.ne'
    have n2 : v j - s ≠ 0 := right_ne_zero_of_mul hpos.1.ne'
    have e : (v j - t)⁻¹ - (v j - s)⁻¹ = (t - s) / ((v j - t) * (v j - s)) := by
      field_simp; ring
    rw [e]
    exact div_le_div_of_nonneg_left (by linarith) hpos.1 hpos.2
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => key j
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_sub_distrib] at hsum
  unfold pbTrace
  rw [← mul_sub]
  calc _ = N⁻¹ * ((Fintype.card ι : ℝ) * ((t - s) / (V + |h0| + δ) ^ 2)) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)

/-- `|m̃(h₀)| ≤ y/δ`. -/
theorem abs_pbTrace_le (hN : 0 < N) (hδ : 0 < δ) (hgap : ∀ j, δ ≤ |v j - h0|) :
    |pbTrace N v h0| ≤ (Fintype.card ι : ℝ) / N / δ := by
  unfold pbTrace
  rw [abs_mul, abs_of_pos (inv_pos.mpr hN)]
  have h1 : |∑ j, (v j - h0)⁻¹| ≤ ∑ _j : ι, δ⁻¹ :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
      rw [abs_inv]; exact inv_anti₀ hδ (hgap j))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  calc _ ≤ N⁻¹ * ((Fintype.card ι : ℝ) * δ⁻¹) :=
        mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hN).le
    _ = _ := by rw [div_eq_mul_inv, div_eq_mul_inv]; ring

/-- `m̃` is continuous on the interval. -/
theorem continuousOn_pbTrace (hgap : ∀ j, δ ≤ |v j - h0|) {S : Set ℝ}
    (hS : ∀ t ∈ S, |t - h0| < δ) : ContinuousOn (pbTrace N v) S := by
  unfold pbTrace
  refine continuousOn_const.mul (continuousOn_finsetSum _ fun j _ => ?_)
  refine (continuousOn_const.sub continuousOn_id).inv₀ fun t ht h => ?_
  have h1 := hS t ht
  have h2 := hgap j
  rw [show v j = t from sub_eq_zero.mp h] at h2
  linarith

/-- The value `-1/a` is outside the image of the interval, so
`|1 + a m̃(h₀)| ≥ c_δ δ |a|` with `c_δ = y/K²`. -/
theorem pole_distance (hN : 0 < N) (hδ : 0 < δ) (hgap : ∀ j, δ ≤ |v j - h0|)
    (hV : ∀ j, |v j| ≤ V) {a : ℝ} (hdet : ∀ t, |t - h0| < δ → 1 + a * pbTrace N v t ≠ 0) :
    (Fintype.card ι : ℝ) / N / (V + |h0| + δ) ^ 2 * δ * |a| ≤ |1 + a * pbTrace N v h0| := by
  set c := (Fintype.card ι : ℝ) / N / (V + |h0| + δ) ^ 2 with hc
  have hc0 : 0 ≤ c := by positivity
  by_contra hcon
  rw [not_le] at hcon
  have ha : a ≠ 0 := by
    rintro rfl
    simp at hcon
    linarith
  have ha' : 0 < |a| := abs_pos.mpr ha
  have h1 : |-a⁻¹ - pbTrace N v h0| < c * δ := by
    have e : |1 + a * pbTrace N v h0| = |-a⁻¹ - pbTrace N v h0| * |a| := by
      rw [← abs_mul, ← abs_neg]
      congr 1
      field_simp
      ring
    rw [e] at hcon
    exact lt_of_mul_lt_mul_right hcon ha'.le
  have hcp : 0 < c := by
    rcases hc0.lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at h1
      linarith [abs_nonneg (-a⁻¹ - pbTrace N v h0)]
  obtain ⟨t, ht1, ht2⟩ := exists_between ((div_lt_iff₀' hcp).mpr h1)
  have ht0 : 0 < t := lt_of_le_of_lt (by positivity) ht1
  rw [div_lt_iff₀' hcp, abs_lt] at ht1
  have i0 : |h0 - h0| < δ := by simpa using hδ
  have i1 : |h0 - t - h0| < δ := by rw [abs_lt]; constructor <;> linarith
  have i2 : |h0 + t - h0| < δ := by rw [abs_lt]; constructor <;> linarith
  have g1 := pbTrace_growth hN hδ hgap hV i1 i0 (by linarith)
  have g2 := pbTrace_growth hN hδ hgap hV i0 i2 (by linarith)
  rw [← hc] at g1 g2
  have hcont : ContinuousOn (pbTrace N v) (Set.Icc (h0 - t) (h0 + t)) :=
    continuousOn_pbTrace hgap fun s hs => by
      rw [abs_lt]; constructor <;> linarith [hs.1, hs.2]
  obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc (by linarith : h0 - t ≤ h0 + t) hcont
    (show -a⁻¹ ∈ Set.Icc _ _ from ⟨by linarith [ht1.1], by linarith [ht1.2]⟩)
  refine hdet s (by rw [abs_lt]; constructor <;> linarith [hs.1, hs.2]) ?_
  rw [hs']
  field_simp
  ring

/-- If `1 + a m̃` stays nonzero on the interval, then its absolute value at the
center is at least `δ² / (2 (V + |h₀| + δ)²)`. -/
theorem one_add_lower (hN : 0 < N) (hδ : 0 < δ) (hgap : ∀ j, δ ≤ |v j - h0|)
    (hV0 : 0 ≤ V) (hV : ∀ j, |v j| ≤ V) {a : ℝ}
    (hdet : ∀ t, |t - h0| < δ → 1 + a * pbTrace N v t ≠ 0) :
    δ ^ 2 / (2 * (V + |h0| + δ) ^ 2) ≤ |1 + a * pbTrace N v h0| := by
  have hK : δ ≤ V + |h0| + δ := by linarith [abs_nonneg h0]
  have hK0 : 0 < V + |h0| + δ := by linarith
  by_cases h : |a * pbTrace N v h0| ≤ 1 / 2
  · have h1 : δ ^ 2 / (2 * (V + |h0| + δ) ^ 2) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [pow_le_pow_left₀ hδ.le hK 2]
    have h2 := neg_abs_le (a * pbTrace N v h0)
    have h3 := le_abs_self (1 + a * pbTrace N v h0)
    linarith
  · rw [not_le, abs_mul] at h
    refine le_trans ?_ (pole_distance hN hδ hgap hV hdet)
    have h1 := mul_le_mul_of_nonneg_left (abs_pbTrace_le hN hδ hgap) (abs_nonneg a)
    have h2 : 1 / 2 * δ ≤ |a| * ((Fintype.card ι : ℝ) / N) := by
      have h3 := h.le.trans h1
      rw [← mul_div_assoc, le_div_iff₀ hδ] at h3
      exact h3
    rw [div_le_iff₀ (by positivity)]
    calc δ ^ 2 = (1 / 2 * δ) * (2 * δ) := by ring
      _ ≤ (|a| * ((Fintype.card ι : ℝ) / N)) * (2 * δ) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = _ := by field_simp

end Scalar

section Main
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n] [Nonempty n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ} {h0 δ : ℝ}

/-- An admissible interval of radius δ gives the complex resolvent bounds
`‖(B - h₀I)⁻¹‖ ≤ δ⁻¹` and `‖(I + m̃(h₀)A)⁻¹‖ ≤ 2 (‖B‖ + |h₀| + δ)² / δ²`. -/
theorem interval_in_D_cx (hB : Bᵀ = B) (hA : Aᵀ = A) (hδ : 0 < δ)
    (hD : Set.Ioo (h0 - δ) (h0 + δ) ⊆ admD B A) :
    ‖(cx B - (h0 : ℂ) • (1 : Matrix p p ℂ))⁻¹‖ ≤ δ⁻¹ ∧
      ‖Rof A (mtilde n B h0 : ℂ)‖ ≤ 2 * (‖cx B‖ + |h0| + δ) ^ 2 / δ ^ 2 := by
  have hBh : (cx B).IsHermitian := real_symmetric_matrix_hermitian B hB
  have hAh : (cx A).IsHermitian := real_symmetric_matrix_hermitian A hA
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hD' : ∀ t, |t - h0| < δ → t ∈ admD B A := fun t ht => by
    rw [abs_lt] at ht
    exact hD ⟨by linarith, by linarith⟩
  have hgap : ∀ j, δ ≤ |hBh.eigenvalues j - h0| := by
    intro j
    by_contra hcon
    exact (hD' _ (not_le.mp hcon)).1 ((mem_spectrum_iff_eig hBh _).mpr ⟨j, rfl⟩)
  have h00 : |h0 - h0| < δ := by simpa using hδ
  refine ⟨(gap_inverse (cx B) hBh h0 δ hδ fun j => ?_).2, ?_⟩
  · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hgap j
  have hK : δ ≤ ‖cx B‖ + |h0| + δ := by linarith [abs_nonneg h0, norm_nonneg (cx B)]
  have hK0 : 0 < ‖cx B‖ + |h0| + δ := by linarith
  have hlow : ∀ i, δ ^ 2 / (2 * (‖cx B‖ + |h0| + δ) ^ 2) ≤
      ‖1 + (hAh.eigenvalues i : ℂ) * (mtilde n B h0 : ℂ)‖ := by
    intro i
    rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_eq_abs, mtilde_eq_pbTrace hBh (hD' h0 h00).1]
    refine one_add_lower hN hδ hgap (norm_nonneg _)
      (fun j => HermitianEigenvalueBound.herm_eig_le_norm _ hBh j) fun t ht => ?_
    rw [← mtilde_eq_pbTrace hBh (hD' t ht).1]
    exact one_add_eig_ne hAh (hD' t ht).2 i
  refine (norm_Rof_le_of_eig hAh (by positivity) ?_ hlow).trans (le_of_eq (inv_div _ _))
  rw [div_le_one (by positivity)]
  linarith [pow_le_pow_left₀ hδ.le hK 2, sq_nonneg (‖cx B‖ + |h0| + δ)]

/-- An admissible real interval of radius `0 < δ ≤ 1` gives
`‖(B - h₀I)⁻¹‖ ≤ δ⁻¹` and `‖(I + m̃(h₀)A)⁻¹‖ ≤ 2 (‖B‖ + |h₀| + 1)² / δ²`. -/
theorem interval_in_D (hB : Bᵀ = B) (hA : Aᵀ = A) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hD : Set.Ioo (h0 - δ) (h0 + δ) ⊆ admD B A) :
    ‖(B - h0 • (1 : Matrix p p ℝ))⁻¹‖ ≤ δ⁻¹ ∧
      ‖(1 + mtilde n B h0 • A)⁻¹‖ ≤ 2 * (‖B‖ + |h0| + 1) ^ 2 / δ ^ 2 := by
  obtain ⟨h1, h2⟩ := interval_in_D_cx hB hA hδ hD
  have h00 : h0 ∈ admD B A := hD ⟨by linarith, by linarith⟩
  have hu : IsUnit (1 + mtilde n B h0 • A) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h00.2)
  rw [← cx_sub_real_smul, ← cx_inv (isUnit_shift_real h00.1), norm_cx] at h1
  rw [Rof, ← cx_one_add_real_smul, ← cx_inv hu, norm_cx, norm_cx] at h2
  refine ⟨h1, h2.trans ?_⟩
  gcongr

end Main

end AnisotropicLocalLaws
