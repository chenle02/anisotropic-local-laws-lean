import AnisotropicLocalLaws.Stieltjes.IntervalMass

/-! # Classical locations from tail masses

`classLoc` defines the descending half-integer quantiles of a finite family size.
`classLoc_mem` and `classLoc_Ioi_le` bound the closed and open tail masses.
`classLoc_eq` gives equality at an atom-free location for a compactly supported probability law.
The comparison lemmas bound a location from tail inequalities.
-/

open MeasureTheory Filter Set Topology

namespace AnisotropicLocalLaws

/-- **The classical location** `γ_j = sup{x : pF([x,∞)) ≥ j - 1/2}`. -/
noncomputable def classLoc (F : Measure ℝ) (p j : ℕ) : ℝ :=
  sSup {x : ℝ | (j : ℝ) - 1 / 2 ≤ p * F.real (Ici x)}

variable {F : Measure ℝ} [IsProbabilityMeasure F] {p j : ℕ} {R : ℝ}

theorem half_index_pos (hj : 1 ≤ j) : (0 : ℝ) < (j : ℝ) - 1 / 2 := by
  have : (1 : ℝ) ≤ j := by exact_mod_cast hj
  linarith

/-- Beyond the support the tail is `0`, so its points are not in the set defining `γ_j`. -/
theorem le_of_tail (hj : 1 ≤ j) {b x : ℝ} (hb : F.real (Ioi b) = 0)
    (hx : (j : ℝ) - 1 / 2 ≤ p * F.real (Ici x)) : x ≤ b := by
  by_contra h
  have h1 : F.real (Ici x) = 0 := le_antisymm
    ((measureReal_mono (Ici_subset_Ioi.mpr (not_le.mp h))).trans hb.le) measureReal_nonneg
  rw [h1, mul_zero] at hx
  linarith [half_index_pos hj]

omit [IsProbabilityMeasure F] in
theorem tail_eq_zero (hR : F (Icc (-R) R)ᶜ = 0) : F.real (Ioi R) = 0 := by
  have h : F (Ioi R) = 0 :=
    measure_mono_null (fun x (hx : R < x) (hm : x ∈ Icc (-R) R) => not_le.mpr hx hm.2) hR
  rw [measureReal_def, h, ENNReal.toReal_zero]

theorem classLoc_bddAbove (hR : F (Icc (-R) R)ᶜ = 0) (hj : 1 ≤ j) :
    BddAbove {x : ℝ | (j : ℝ) - 1 / 2 ≤ p * F.real (Ici x)} :=
  ⟨R, fun _ hx => le_of_tail hj (tail_eq_zero hR) hx⟩

theorem classLoc_nonempty (hR : F (Icc (-R) R)ᶜ = 0) (hjp : j ≤ p) :
    {x : ℝ | (j : ℝ) - 1 / 2 ≤ p * F.real (Ici x)}.Nonempty := by
  refine ⟨-R, ?_⟩
  have h1 : F.real (Ici (-R)) = 1 := by
    have h2 : F (Ici (-R))ᶜ = 0 :=
      measure_mono_null (compl_subset_compl.mpr Icc_subset_Ici_self) hR
    rw [measureReal_def, (prob_compl_eq_zero_iff measurableSet_Ici).mp h2, ENNReal.toReal_one]
  have h3 : (j : ℝ) ≤ p := by exact_mod_cast hjp
  change (j : ℝ) - 1 / 2 ≤ p * F.real (Ici (-R))
  rw [h1]
  linarith

/-- The supremum is attained: `pF([γ_j,∞)) ≥ j - 1/2`. -/
theorem classLoc_mem (hR : F (Icc (-R) R)ᶜ = 0) (hj : 1 ≤ j) (hjp : j ≤ p) :
    (j : ℝ) - 1 / 2 ≤ p * F.real (Ici (classLoc F p j)) := by
  obtain ⟨u, hu, hlim, hmem⟩ :=
    exists_seq_tendsto_sSup (classLoc_nonempty hR hjp) (classLoc_bddAbove (p := p) hR hj)
  have h1 : Ici (classLoc F p j) = ⋂ k, Ici (u k) := by
    ext x
    simp only [mem_Ici, mem_iInter]
    exact ⟨fun h k => (le_csSup (classLoc_bddAbove hR hj) (hmem k)).trans h,
      fun h => le_of_tendsto' hlim h⟩
  have h2 : Tendsto (fun k => F (Ici (u k))) atTop (𝓝 (F (Ici (classLoc F p j)))) := by
    rw [h1]
    exact tendsto_measure_iInter_atTop (fun k => measurableSet_Ici.nullMeasurableSet)
      (fun a b hab => Ici_subset_Ici.mpr (hu hab)) ⟨0, measure_ne_top _ _⟩
  have h3 := ((ENNReal.tendsto_toReal (measure_ne_top F _)).comp h2).const_mul (p : ℝ)
  exact ge_of_tendsto' h3 hmem

/-- `pF((γ_j,∞)) ≤ j - 1/2`. -/
theorem classLoc_Ioi_le (hR : F (Icc (-R) R)ᶜ = 0) (hj : 1 ≤ j) :
    p * F.real (Ioi (classLoc F p j)) ≤ (j : ℝ) - 1 / 2 := by
  set g := classLoc F p j with hg
  obtain ⟨u, hu, hgt, hlim⟩ := exists_seq_strictAnti_tendsto g
  have h1 : Ioi g = ⋃ k, Ici (u k) := by
    ext x
    simp only [mem_Ioi, mem_iUnion, mem_Ici]
    constructor
    · intro hx
      exact ((hlim.eventually (gt_mem_nhds hx)).exists).imp fun _ h => h.le
    · rintro ⟨k, hk⟩
      exact (hgt k).trans_le hk
  have h2 : Tendsto (fun k => F (Ici (u k))) atTop (𝓝 (F (Ioi g))) := by
    rw [h1]
    exact tendsto_measure_iUnion_atTop fun a b hab => Ici_subset_Ici.mpr (hu.antitone hab)
  have h3 := ((ENNReal.tendsto_toReal (measure_ne_top F _)).comp h2).const_mul (p : ℝ)
  refine le_of_tendsto' h3 fun k => ?_
  by_contra hk
  exact absurd (le_csSup (classLoc_bddAbove (p := p) hR hj) (not_le.mp hk).le)
    (not_le.mpr (hgt k))

theorem real_Ici_eq_Ioi {x : ℝ} (hx : F.real {x} = 0) : F.real (Ici x) = F.real (Ioi x) := by
  refine le_antisymm ?_ (measureReal_mono Ioi_subset_Ici_self)
  have h1 : Ici x ⊆ {x} ∪ Ioi x := fun t (ht : x ≤ t) => ht.eq_or_lt.imp Eq.symm id
  calc F.real (Ici x) ≤ F.real ({x} ∪ Ioi x) := measureReal_mono h1
    _ ≤ F.real {x} + F.real (Ioi x) := measureReal_union_le _ _
    _ = F.real (Ioi x) := by rw [hx, zero_add]

/-- At an atom-free classical location of a bounded probability law,
`p F([γ_j, ∞)) = j - 1/2` for `1 ≤ j ≤ p`. -/
theorem classLoc_eq (hR : F (Icc (-R) R)ᶜ = 0) (hj : 1 ≤ j) (hjp : j ≤ p)
    (hx : F.real {classLoc F p j} = 0) :
    p * F.real (Ici (classLoc F p j)) = (j : ℝ) - 1 / 2 := by
  refine le_antisymm ?_ (classLoc_mem hR hj hjp)
  rw [real_Ici_eq_Ioi hx]
  exact classLoc_Ioi_le hR hj

/-- At an atom-free classical location of a bounded probability law,
`p F((-∞, γ_j]) = p + 1 - j - 1/2` for `1 ≤ j ≤ p`. -/
theorem classLoc_eq_left (hR : F (Icc (-R) R)ᶜ = 0) (hj : 1 ≤ j) (hjp : j ≤ p)
    (hx : F.real {classLoc F p j} = 0) :
    p * F.real (Iic (classLoc F p j)) = ((p : ℝ) + 1 - j) - 1 / 2 := by
  have h1 := classLoc_eq hR hj hjp hx
  have h2 : F.real (Iic (classLoc F p j)) = 1 - F.real (Ioi (classLoc F p j)) := by
    rw [← probReal_compl_eq_one_sub measurableSet_Ioi, compl_Ioi]
  rw [h2, ← real_Ici_eq_Ioi hx, mul_sub, h1]
  ring

theorem le_classLoc (hR : F (Icc (-R) R)ᶜ = 0) (hj : 1 ≤ j) {x : ℝ}
    (hx : (j : ℝ) - 1 / 2 ≤ p * F.real (Ici x)) : x ≤ classLoc F p j :=
  le_csSup (classLoc_bddAbove hR hj) hx

theorem classLoc_le (hR : F (Icc (-R) R)ᶜ = 0) (hj : 1 ≤ j) (hjp : j ≤ p) {x : ℝ}
    (hx : p * F.real (Ici x) < (j : ℝ) - 1 / 2) : classLoc F p j ≤ x := by
  by_contra h
  have h1 := classLoc_mem hR hj hjp
  have h2 : F.real (Ici (classLoc F p j)) ≤ F.real (Ici x) :=
    measureReal_mono (Ici_subset_Ici.mpr (not_le.mp h).le)
  linarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) p)]

end AnisotropicLocalLaws
