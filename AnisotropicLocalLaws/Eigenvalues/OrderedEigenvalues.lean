import AnisotropicLocalLaws.Eigenvalues.Counting
import AnisotropicLocalLaws.Eigenvalues.Reflection

/-! # Ordered eigenvalues and upper and lower counts

`ordEig` gives the decreasing eigenvalue list with indices starting at one.
`le_eigCount_iff` and `le_lowCount_iff` relate eigenvalue inequalities to upper and lower counts.
`eigCount_refl` identifies the upper count of a reflected matrix with the original lower count,
and gives the same identity for the deterministic measures.
-/

open MeasureTheory Filter Set Topology
open AnisotropicLocalLaws.StieltjesTransform (stieltjes)
open AnisotropicLocalLaws.EmpiricalMeasure (empiricalMeasure)
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace AnisotropicLocalLaws

section Order
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}

/-- The j-th largest eigenvalue for `1 ≤ j ≤ p`, using position j - 1 of the decreasing list.
The value is zero when j - 1 is outside the list. -/
noncomputable def ordEig (hH : H.IsHermitian) (j : ℕ) : ℝ :=
  if h : j - 1 < Fintype.card ι then hH.eigenvalues₀ ⟨j - 1, h⟩ else 0

/-- `#{j : λ_j ≤ E}`, the count from `-∞`. -/
noncomputable def lowCount (hH : H.IsHermitian) (E : ℝ) : ℕ :=
  (Finset.univ.filter fun j => hH.eigenvalues j ≤ E).card

theorem ordEig_of_le (hH : H.IsHermitian) {j : ℕ} (hj : 1 ≤ j) (hjp : j ≤ Fintype.card ι) :
    ordEig hH j = hH.eigenvalues₀ ⟨j - 1, by omega⟩ := by
  rw [ordEig, dite_eq_left (by omega : j - 1 < Fintype.card ι)]

/-- `λ_j` is one of the eigenvalues. -/
theorem exists_ordEig (hH : H.IsHermitian) {j : ℕ} (hj : 1 ≤ j) (hjp : j ≤ Fintype.card ι) :
    ∃ i, ordEig hH j = hH.eigenvalues i := by
  refine ⟨Fintype.equivOfCardEq (Fintype.card_fin _) ⟨j - 1, by omega⟩, ?_⟩
  rw [ordEig_of_le hH hj hjp, Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply]

/-- Counting the eigenvalues is counting the ordered list. -/
theorem card_filter_eig (hH : H.IsHermitian) (P : ℝ → Prop) [DecidablePred P] :
    (Finset.univ.filter fun j => P (hH.eigenvalues j)).card =
      (Finset.univ.filter fun j => P (hH.eigenvalues₀ j)).card := by
  refine Finset.card_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm fun i => ?_
  rw [Finset.mem_filter, Finset.mem_filter]
  exact ⟨fun h => ⟨Finset.mem_univ _, h.2⟩, fun h => ⟨Finset.mem_univ _, h.2⟩⟩

/-- **`𝔑(E) ≥ j` if and only if `λ_j ≥ E`.** -/
theorem le_eigCount_iff (hH : H.IsHermitian) {j : ℕ} (hj : 1 ≤ j) (hjp : j ≤ Fintype.card ι)
    (E : ℝ) : j ≤ eigCount hH E ↔ E ≤ ordEig hH j := by
  rw [ordEig_of_le hH hj hjp, eigCount, card_filter_eig hH fun x => E ≤ x]
  set a : Fin (Fintype.card ι) := ⟨j - 1, by omega⟩ with ha
  constructor
  · intro h
    by_contra hc
    have h1 : (Finset.univ.filter fun k => E ≤ hH.eigenvalues₀ k) ⊆ Finset.Iio a := by
      intro k hk
      rw [Finset.mem_filter_univ] at hk
      rw [Finset.mem_Iio]
      by_contra hk'
      exact hc (hk.trans (hH.eigenvalues₀_antitone (not_lt.mp hk')))
    have h2 := h.trans (Finset.card_le_card h1)
    rw [Fin.card_Iio, ha] at h2
    simp only at h2
    omega
  · intro h
    have h1 : Finset.Iic a ⊆ Finset.univ.filter fun k => E ≤ hH.eigenvalues₀ k := by
      intro k hk
      rw [Finset.mem_filter_univ]
      exact h.trans (hH.eigenvalues₀_antitone (Finset.mem_Iic.mp hk))
    have h2 := Finset.card_le_card h1
    rw [Fin.card_Iic, ha] at h2
    simp only at h2
    omega

/-- **`#{k : λ_k ≤ E} ≥ p+1-j` if and only if `λ_j ≤ E`.** -/
theorem le_lowCount_iff (hH : H.IsHermitian) {j : ℕ} (hj : 1 ≤ j) (hjp : j ≤ Fintype.card ι)
    (E : ℝ) : Fintype.card ι + 1 - j ≤ lowCount hH E ↔ ordEig hH j ≤ E := by
  rw [ordEig_of_le hH hj hjp, lowCount, card_filter_eig hH fun x => x ≤ E]
  set a : Fin (Fintype.card ι) := ⟨j - 1, by omega⟩ with ha
  constructor
  · intro h
    by_contra hc
    have h1 : (Finset.univ.filter fun k => hH.eigenvalues₀ k ≤ E) ⊆ Finset.Ioi a := by
      intro k hk
      rw [Finset.mem_filter_univ] at hk
      rw [Finset.mem_Ioi]
      by_contra hk'
      exact hc ((hH.eigenvalues₀_antitone (not_lt.mp hk')).trans hk)
    have h2 := h.trans (Finset.card_le_card h1)
    rw [Fin.card_Ioi, ha] at h2
    simp only at h2
    omega
  · intro h
    have h1 : Finset.Ici a ⊆ Finset.univ.filter fun k => hH.eigenvalues₀ k ≤ E := by
      intro k hk
      rw [Finset.mem_filter_univ]
      exact (hH.eigenvalues₀_antitone (Finset.mem_Ici.mp hk)).trans h
    have h2 := Finset.card_le_card h1
    rw [Fin.card_Ici, ha] at h2
    simp only at h2
    omega

theorem lowCount_eq [Nonempty ι] (hH : H.IsHermitian) (E : ℝ) :
    (lowCount hH E : ℝ) = Fintype.card ι * (empiricalMeasure hH.eigenvalues).real (Iic E) := by
  have h0 : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [measureReal_def, EmpiricalMeasure.empiricalMeasure, Measure.smul_apply,
    Measure.finsetSum_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, mul_inv_cancel_left₀ h0,
    ENNReal.toReal_sum fun j _ => measure_ne_top _ _, lowCount, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Measure.dirac_apply' _ measurableSet_Iic, indicator_apply]
  by_cases h : hH.eigenvalues j ≤ E <;> simp [h]

end Order

section Refl
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ}

/-- `pF((-∞,E])`. -/
noncomputable def lowDet (B : Matrix p p ℝ) (A : Matrix n n ℝ) (E : ℝ) : ℝ :=
  Fintype.card p * (detLaw B A).real (Iic E)

/-- The empirical spectral distribution of `-H`. -/
theorem empirical_refl [Nonempty p] [Nonempty n] (hB : Bᵀ = B) (hA : Aᵀ = A) (Z : Matrix n p ℝ) :
    empiricalMeasure (physH_hermitian (symm_refl hB) (symm_refl hA) Z).eigenvalues =
      (empiricalMeasure (physH_hermitian hB hA Z).eigenvalues).map Neg.neg := by
  have := EmpiricalMeasure.isProbabilityMeasure_empiricalMeasure
    (physH_hermitian (symm_refl hB) (symm_refl hA) Z).eigenvalues
  have := EmpiricalMeasure.isProbabilityMeasure_empiricalMeasure
    (physH_hermitian hB hA Z).eigenvalues
  refine CauchyTransform.measure_eq_of_stieltjes_eq fun z hz => ?_
  have hz' : 0 < (-conj z).im := by simpa using hz
  have hy : (((Fintype.card p : ℝ) / Fintype.card n : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    have h1 : (0 : ℝ) < Fintype.card p := by exact_mod_cast Fintype.card_pos
    have h2 : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
    positivity
  refine mul_left_cancel₀ hy ?_
  rw [← mn_eq_stieltjes (symm_refl hB) (symm_refl hA) Z _ z hz, stieltjes_map_neg, mul_neg,
    mn_refl hB hA hz, mn_eq_stieltjes hB hA Z (physH_hermitian hB hA Z) _ hz', map_mul,
    Complex.conj_ofReal]

/-- **The count of `-H` above `-E` is the count of `H` below `E`**, and the same for `F`. -/
theorem eigCount_refl [Nonempty p] [Nonempty n] (hB : Bᵀ = B) (hA : Aᵀ = A) (Z : Matrix n p ℝ)
    (E : ℝ) :
    eigCount (physH_hermitian (symm_refl hB) (symm_refl hA) Z) (-E) =
        lowCount (physH_hermitian hB hA Z) E ∧
      detCount (-B) (-A) (-E) = lowDet B A E := by
  have h : (Neg.neg ⁻¹' Ici (-E) : Set ℝ) = Iic E := by ext x; simp
  constructor
  · have h1 := eigCount_eq (physH_hermitian (symm_refl hB) (symm_refl hA) Z) (-E)
    rw [empirical_refl hB hA Z, map_neg_real, h, ← lowCount_eq] at h1
    exact_mod_cast h1
  · rw [detCount, detLaw_refl hB hA, map_neg_real, h, lowDet]

/-- If `H` has no eigenvalue at or below `-c`, then `-H` has none at or above `c`. -/
theorem eig_refl_lt [Nonempty p] [Nonempty n] (hB : Bᵀ = B) (hA : Aᵀ = A) (Z : Matrix n p ℝ)
    {c : ℝ} (h : ∀ j, -c < (physH_hermitian hB hA Z).eigenvalues j) :
    ∀ j, (physH_hermitian (symm_refl hB) (symm_refl hA) Z).eigenvalues j < c := by
  have h1 := (eigCount_refl hB hA Z (-c)).1
  have h2 : lowCount (physH_hermitian hB hA Z) (-c) = 0 := by
    rw [lowCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun j _ => not_le.mpr (h j)
  rw [h2, neg_neg, eigCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h1
  exact fun j => not_le.mp (h1 (Finset.mem_univ j))

end Refl

end AnisotropicLocalLaws
