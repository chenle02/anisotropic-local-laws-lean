import Mathlib

/-! # Finite interval decompositions of compact real sets

`cellOf` partitions the complement of a finite real set into intervals.
`compact_decomp` decomposes a compact set whose complement is a finite union
of intervals into finitely many ordered compact intervals.
`compact_decomp_atoms` separates the isolated points from the nondegenerate intervals.
-/

open Set Topology

namespace AnisotropicLocalLaws

/-- The points outside `Z` that have exactly the points of `T` on their left. -/
def cellOf (Z : Finset ℝ) (T : Finset ℝ) : Set ℝ := {h | h ∉ Z ∧ Z.filter (· < h) = T}

theorem cellOf_ordConnected (Z T : Finset ℝ) : (cellOf Z T).OrdConnected := by
  refine ⟨fun a ha b hb c hc => ?_⟩
  have hsub : ∀ x y : ℝ, x ≤ y → Z.filter (· < x) ⊆ Z.filter (· < y) := fun x y hxy t ht => by
    rw [Finset.mem_filter] at ht ⊢
    exact ⟨ht.1, ht.2.trans_le hxy⟩
  have hT : Z.filter (· < c) = T := by
    refine Finset.Subset.antisymm ?_ ?_
    · rw [← hb.2]; exact hsub c b hc.2
    · rw [← ha.2]; exact hsub a c hc.1
  refine ⟨fun hcZ => ?_, hT⟩
  have hcb : c < b := lt_of_le_of_ne hc.2 fun h => hb.1 (h ▸ hcZ)
  have h1 : c ∈ Z.filter (· < b) := Finset.mem_filter.mpr ⟨hcZ, hcb⟩
  rw [hb.2, ← hT] at h1
  exact lt_irrefl _ (Finset.mem_filter.mp h1).2

/-- The complement of `Z` is the union of the cells, over the finitely many subsets `T` of `Z`. -/
theorem mem_cellOf (Z : Finset ℝ) {h : ℝ} (hh : h ∉ Z) :
    h ∈ cellOf Z (Z.filter (· < h)) ∧ Z.filter (· < h) ∈ Z.powerset :=
  ⟨⟨hh, rfl⟩, Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩

section Decomp
variable {S : Set ℝ} {κ : Type*} {J : κ → Set ℝ}

/-- Two points of `S` with the same pieces of the complement on their left have no gap between
them. -/
theorem Icc_subset_of_left_eq (hJ : ∀ i, (J i).OrdConnected) (hS : Sᶜ = ⋃ i, J i) {s t : ℝ}
    (hs : s ∈ S) (ht : t ∈ S) (h : {i | ∃ g ∈ J i, g < s} = {i | ∃ g ∈ J i, g < t}) :
    Icc s t ⊆ S := by
  intro g hg
  by_contra hgS
  have hg' : g ∈ ⋃ i, J i := by rw [← hS]; exact hgS
  obtain ⟨i, hi⟩ := mem_iUnion.mp hg'
  have h1 : g < t := lt_of_le_of_ne hg.2 fun e => hgS (e ▸ ht)
  have h2 : i ∈ {i | ∃ g ∈ J i, g < s} := by rw [h]; exact ⟨g, hi, h1⟩
  obtain ⟨g', hg', h3⟩ := h2
  have h4 : s ∈ Sᶜ := by
    rw [hS]; exact mem_iUnion.mpr ⟨i, (hJ i).out hg' hi ⟨h3.le, hg.1⟩⟩
  exact h4 hs

theorem component_eq_of_left_eq (hJ : ∀ i, (J i).OrdConnected) (hS : Sᶜ = ⋃ i, J i) {s t : ℝ}
    (hs : s ∈ S) (ht : t ∈ S) (h : {i | ∃ g ∈ J i, g < s} = {i | ∃ g ∈ J i, g < t}) :
    connectedComponentIn S s = connectedComponentIn S t := by
  rcases le_total s t with hst | hst
  · exact connectedComponentIn_eq (isPreconnected_Icc.subset_connectedComponentIn
      (left_mem_Icc.mpr hst) (Icc_subset_of_left_eq hJ hS hs ht h) (right_mem_Icc.mpr hst))
  · exact (connectedComponentIn_eq (isPreconnected_Icc.subset_connectedComponentIn
      (left_mem_Icc.mpr hst) (Icc_subset_of_left_eq hJ hS ht hs h.symm)
      (right_mem_Icc.mpr hst))).symm

theorem finite_components [Finite κ] (hJ : ∀ i, (J i).OrdConnected) (hS : Sᶜ = ⋃ i, J i) :
    (connectedComponentIn S '' S).Finite := by
  classical
  let f : Set κ → Set ℝ := fun U =>
    if h : ∃ s ∈ S, {i | ∃ g ∈ J i, g < s} = U then connectedComponentIn S h.choose else ∅
  refine (Set.finite_range f).subset ?_
  rintro _ ⟨s, hs, rfl⟩
  have h : ∃ t ∈ S, {i | ∃ g ∈ J i, g < t} = {i | ∃ g ∈ J i, g < s} := ⟨s, hs, rfl⟩
  refine ⟨{i | ∃ g ∈ J i, g < s}, ?_⟩
  simp only [f]
  rw [dite_eq_left h]
  exact component_eq_of_left_eq hJ hS h.choose_spec.1 hs h.choose_spec.2

/-- A component of a compact subset of the line is a compact interval. -/
theorem component_eq_Icc (hc : IsCompact S) {s : ℝ} (hs : s ∈ S) :
    connectedComponentIn S s =
      Icc (sInf (connectedComponentIn S s)) (sSup (connectedComponentIn S s)) := by
  refine eq_Icc_of_connected_compact (isConnected_connectedComponentIn_iff.mpr hs) ?_
  refine hc.of_isClosed_subset ?_ (connectedComponentIn_subset S s)
  refine isClosed_of_closure_subset ?_
  exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
    (subset_closure (mem_connectedComponentIn hs))
    (hc.isClosed.closure_subset_iff.mpr (connectedComponentIn_subset S s))

/-- **Components of a compact set whose complement is a finite union of intervals.** -/
theorem compact_decomp [Finite κ] (hc : IsCompact S) (hJ : ∀ i, (J i).OrdConnected)
    (hS : Sᶜ = ⋃ i, J i) :
    ∃ (N : ℕ) (l u : Fin N → ℝ), (∀ k, l k ≤ u k) ∧ (∀ j k, j < k → u j < l k) ∧
      S = ⋃ k, Icc (l k) (u k) := by
  set C := connectedComponentIn S with hC
  have hfin : {x | x ∈ S ∧ sInf (C x) = x}.Finite := by
    refine ((finite_components hJ hS).image sInf).subset ?_
    rintro x ⟨hx, h⟩
    exact ⟨C x, ⟨x, hx, rfl⟩, h⟩
  set L := hfin.toFinset with hL
  have hmem : ∀ x, x ∈ L ↔ x ∈ S ∧ sInf (C x) = x := fun x => by simp [hL]
  set e := L.orderEmbOfFin rfl with he
  have heL : ∀ k, e k ∈ S ∧ sInf (C (e k)) = e k := fun k =>
    (hmem _).mp (L.orderEmbOfFin_mem rfl k)
  have hI : ∀ k, C (e k) = Icc (e k) (sSup (C (e k))) := fun k => by
    have h := component_eq_Icc hc (heL k).1
    rw [← hC, (heL k).2] at h
    exact h
  have hself : ∀ k, e k ∈ Icc (e k) (sSup (C (e k))) := fun k => by
    rw [← hI k]; exact mem_connectedComponentIn (heL k).1
  refine ⟨L.card, e, fun k => sSup (C (e k)), fun k => (hself k).2, fun j k hjk => ?_, ?_⟩
  · by_contra hcon
    rw [not_lt] at hcon
    have hlt : e j < e k := e.strictMono hjk
    have h1 : e k ∈ C (e j) := by rw [hI j]; exact ⟨hlt.le, hcon⟩
    have h2 : C (e j) = C (e k) := connectedComponentIn_eq h1
    have h3 := (heL k).2
    rw [← h2, (heL j).2] at h3
    exact hlt.ne h3
  · ext x
    rw [mem_iUnion]
    constructor
    · intro hx
      have h1 := component_eq_Icc hc hx
      have hxC : x ∈ C x := mem_connectedComponentIn hx
      set a := sInf (C x) with ha
      have haC : a ∈ C x := by
        rw [← hC] at h1
        rw [h1] at hxC ⊢
        exact ⟨le_rfl, hxC.1.trans hxC.2⟩
      have h2 : C x = C a := connectedComponentIn_eq haC
      have haL : a ∈ L := (hmem a).mpr ⟨connectedComponentIn_subset S x haC, by rw [← h2]⟩
      have : a ∈ Set.range e := by rw [he, Finset.range_orderEmbOfFin]; exact haL
      obtain ⟨k, hk⟩ := this
      exact ⟨k, by rw [← hI k, hk, ← h2]; exact hxC⟩
    · rintro ⟨k, hk⟩
      rw [← hI k] at hk
      exact connectedComponentIn_subset S _ hk

/-- **The same with the one-point components apart.** The finite set `P` consists of the isolated
points of `S`, and the interval components are nondegenerate and ordered from left to right. -/
theorem compact_decomp_atoms [Finite κ] (hc : IsCompact S) (hJ : ∀ i, (J i).OrdConnected)
    (hS : Sᶜ = ⋃ i, J i) :
    ∃ (P : Finset ℝ) (N : ℕ) (l u : Fin N → ℝ), (∀ k, l k < u k) ∧ (∀ j k, j < k → u j < l k) ∧
      S = (P : Set ℝ) ∪ ⋃ k, Icc (l k) (u k) ∧ (∀ k, ∀ g ∈ P, g < l k ∨ u k < g) ∧
      ∀ g ∈ P, ∃ δ > 0, Ioo (g - δ) (g + δ) ∩ S = {g} := by
  classical
  obtain ⟨M, l, u, hlu, hord, hSU⟩ := compact_decomp hc hJ hS
  have hsep : ∀ j k, j ≠ k → u j < l k ∨ u k < l j := fun j k h =>
    (lt_or_gt_of_ne h).imp (hord j k) (hord k j)
  set D := Finset.univ.filter fun k : Fin M => l k < u k with hD
  set e := D.orderEmbOfFin rfl with he
  have heD : ∀ k, l (e k) < u (e k) := fun k =>
    (Finset.mem_filter.mp (D.orderEmbOfFin_mem rfl k)).2
  refine ⟨(Finset.univ.filter fun k : Fin M => l k = u k).image l, D.card, l ∘ e, u ∘ e, heD,
    fun j k hjk => hord _ _ (e.strictMono hjk), ?_, ?_, ?_⟩
  · ext x
    rw [hSU, mem_union, mem_iUnion, mem_iUnion, Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro ⟨k, hk⟩
      rcases (hlu k).eq_or_lt with h | h
      · refine Or.inl ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, ?_⟩
        exact le_antisymm hk.1 (h ▸ hk.2)
      · have : k ∈ Set.range e := by
          rw [he, Finset.range_orderEmbOfFin]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        obtain ⟨i, rfl⟩ := this
        exact Or.inr ⟨i, hk⟩
    · rintro (⟨k, hk, rfl⟩ | ⟨k, hk⟩)
      · exact ⟨k, le_rfl, hlu k⟩
      · exact ⟨e k, hk⟩
  · intro k g hg
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hg
    have hj' := (Finset.mem_filter.mp hj).2
    have hne : j ≠ e k := fun h => (heD k).ne (h ▸ hj')
    rcases hsep j (e k) hne with h | h
    · exact Or.inl (by rw [hj']; exact h)
    · exact Or.inr h
  · intro g hg
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hg
    have hj' := (Finset.mem_filter.mp hj).2
    set R := ⋃ k ∈ (Finset.univ.erase j : Finset (Fin M)), Icc (l k) (u k) with hR
    have hRc : IsClosed R := isClosed_biUnion_finset fun k _ => isClosed_Icc
    have hgR : l j ∈ Rᶜ := by
      intro h
      simp only [hR, mem_iUnion] at h
      obtain ⟨k, hk, h2⟩ := h
      rcases hsep j k (Finset.ne_of_mem_erase hk).symm with h3 | h3
      · have := h2.1; linarith
      · have := h2.2; linarith
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp hRc.isOpen_compl _ hgR
    refine ⟨δ, hδ, ?_⟩
    ext x
    rw [← Real.ball_eq_Ioo, mem_inter_iff, mem_singleton_iff, hSU]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨k, hk⟩ := mem_iUnion.mp h2
      by_cases hkj : k = j
      · subst hkj
        exact le_antisymm (hj' ▸ hk.2) hk.1
      · refine absurd ?_ (hb h1)
        simp only [hR, mem_iUnion]
        exact ⟨k, Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ _⟩, hk⟩
    · rintro rfl
      exact ⟨Metric.mem_ball_self hδ, mem_iUnion.mpr ⟨j, le_rfl, hlu j⟩⟩

end Decomp

end AnisotropicLocalLaws
