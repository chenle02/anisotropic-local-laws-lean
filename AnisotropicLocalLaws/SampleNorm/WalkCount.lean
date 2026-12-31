import AnisotropicLocalLaws.SampleNorm.NormBound

/-! # Counting normalized surviving walks

`openPotential` tracks the active edges during first and second traversals.
`ambiguous_count_le_neutral` bounds ambiguous closings by neutral steps.
`encodeWalk_injective` encodes normalized surviving walks injectively, and
`walk_count_bound` proves the resulting ordered-walk bound at every order.
-/

namespace AnisotropicLocalLaws.WalkCount

open scoped BigOperators

/-- Vertices incident to at least one currently open tree edge. -/
def openVertices
    (v : ℕ)
    (S : Finset (Sym2 (Fin v)))
    : Finset (Fin v) := S.biUnion Sym2.toFinset

/-- The number of incident vertices minus the number of open edges, less one
when the current vertex is incident to an open edge. -/
def openPotential
    (v : ℕ)
    (S : Finset (Sym2 (Fin v)))
    (u : Fin v)
    : ℤ := (openVertices v S).card - (S.card : ℤ) -
      if u ∈ openVertices v S then 1 else 0

/-- The source admits two different currently open outgoing edges. -/
abbrev ambiguousSource
    (v : ℕ)
    (S : Finset (Sym2 (Fin v)))
    (u : Fin v)
    : Prop := ∃ e ∈ S, ∃ f ∈ S, e ≠ f ∧ u ∈ e ∧ u ∈ f

theorem openVertices_insert
    (v : ℕ)
    (S : Finset (Sym2 (Fin v)))
    (u w : Fin v)
    : openVertices v (insert s(u, w) S) = insert u (insert w (openVertices v S)) := by
  classical
  ext x
  simp [openVertices, Sym2.mem_iff, or_left_comm, or_assoc]

theorem ambiguousSource_erase_iff
    (v : ℕ)
    (S : Finset (Sym2 (Fin v)))
    (u w : Fin v)
    (he : s(u, w) ∈ S)
    : ambiguousSource v S u ↔ u ∈ openVertices v (S.erase s(u, w)) := by
  classical
  constructor
  · rintro ⟨e, he', f, hf, hne, hu, hv⟩
    by_cases h : e = s(u, w)
    · exact Finset.mem_biUnion.mpr ⟨f, Finset.mem_erase.mpr ⟨by
        intro hf'
        exact hne (h.trans hf'.symm), hf⟩, Sym2.mem_toFinset.mpr hv⟩
    · exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_erase.mpr ⟨h, he'⟩,
        Sym2.mem_toFinset.mpr hu⟩
  · intro hu
    obtain ⟨e, he', hue⟩ := Finset.mem_biUnion.mp hu
    exact ⟨s(u, w), he, e, (Finset.mem_erase.mp he').2,
      (Finset.mem_erase.mp he').1.symm, by simp [Sym2.mem_iff],
      Sym2.mem_toFinset.mp hue⟩

theorem nonambiguous_edge_unique
    (v : ℕ)
    (S : Finset (Sym2 (Fin v)))
    (u a b : Fin v)
    (ha : s(u, a) ∈ S)
    (hb : s(u, b) ∈ S)
    (hn : ¬ ambiguousSource v S u)
    : a = b := by
  have he : s(u, a) = s(u, b) := by
    by_contra h
    exact hn ⟨s(u, a), ha, s(u, b), hb, h,
      by simp [Sym2.mem_iff], by simp [Sym2.mem_iff]⟩
  rcases Sym2.eq_iff.mp he with h | h
  · exact h.2
  · exact h.2.trans h.1

/-- Discovering a genuinely new vertex leaves the potential unchanged. -/
theorem openPotential_insert_fresh
    (v : ℕ)
    (S : Finset (Sym2 (Fin v)))
    (u w : Fin v)
    (hne : u ≠ w)
    (hf : w ∉ openVertices v S)
    : openPotential v (insert s(u, w) S) w = openPotential v S u := by
  classical
  have he : s(u, w) ∉ S := by
    intro h
    exact hf (Finset.mem_biUnion.mpr ⟨s(u, w), h, by simp [Sym2.mem_toFinset]⟩)
  rw [openPotential, openPotential, openVertices_insert,
    Finset.card_insert_of_notMem he]
  by_cases hu : u ∈ openVertices v S <;>
    simp [Finset.card_insert_eq_ite, hu, hf, hne] <;> omega

/-- Closing an open nonloop edge increases the potential by exactly one
when its source is ambiguous, and by zero otherwise. -/
theorem openPotential_erase
    (v : ℕ)
    (S : Finset (Sym2 (Fin v)))
    (u w : Fin v)
    (hne : u ≠ w)
    (he : s(u, w) ∈ S)
    : openPotential v (S.erase s(u, w)) w = openPotential v S u +
      if ambiguousSource v S u then 1 else 0 := by
  classical
  let R := S.erase s(u, w)
  have hR : s(u, w) ∉ R := Finset.notMem_erase _ _
  have hS : insert s(u, w) R = S := Finset.insert_erase he
  have hv : openVertices v S = insert u (insert w (openVertices v R)) := by
    rw [← hS, openVertices_insert]
  have hc : S.card = R.card + 1 := by
    rw [← hS, Finset.card_insert_of_notMem hR]
  have hu : u ∈ openVertices v S := by rw [hv]; simp
  rw [openPotential, openPotential, hc]
  simp only [hu, if_true]
  simp only [ambiguousSource_erase_iff v S u w he]
  change (openVertices v R).card - (R.card : ℤ) -
      (if w ∈ openVertices v R then 1 else 0) =
    (openVertices v S).card - ((R.card + 1 : ℕ) : ℤ) - 1 +
      (if u ∈ openVertices v R then 1 else 0)
  rw [hv]
  by_cases huR : u ∈ openVertices v R <;>
    by_cases hwR : w ∈ openVertices v R <;>
      simp [Finset.card_insert_eq_ite, huR, hwR, hne] <;> omega

/-- A neutral jump can reduce this potential by at most one. -/
theorem openPotential_jump
    (v : ℕ)
    (S : Finset (Sym2 (Fin v)))
    (u w : Fin v)
    : openPotential v S u - 1 ≤ openPotential v S w := by
  classical
  unfold openPotential
  split_ifs <;> omega

/-- Telescoping over the step indices of a finite walk. -/
theorem sum_step_difference
    (k : ℕ)
    (f : Fin (k + 1) → ℤ)
    : ∑ t : Fin k, (f t.succ - f t.castSucc) = f (Fin.last k) - f 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have h := ih (fun t => f t.castSucc)
    simp only [Fin.castSucc_succ] at h
    rw [h]
    simp

/-- In a traversal process starting and ending with no open edges,
the number of ambiguous closing steps is at most the number of neutral steps. -/
theorem ambiguous_count_le_neutral
    (k v : ℕ)
    (σ : Fin (k + 1) → Fin v)
    (S : Fin (k + 1) → Finset (Sym2 (Fin v)))
    (m : Fin k → Fin 3)
    (hstart : S 0 = ∅)
    (hend : S (Fin.last k) = ∅)
    (hplus : ∀ t, m t = 0 → σ t.castSucc ≠ σ t.succ ∧
      σ t.succ ∉ openVertices v (S t.castSucc) ∧
      S t.succ = insert s(σ t.castSucc, σ t.succ) (S t.castSucc))
    (hminus : ∀ t, m t = 1 → σ t.castSucc ≠ σ t.succ ∧
      s(σ t.castSucc, σ t.succ) ∈ S t.castSucc ∧
      S t.succ = (S t.castSucc).erase s(σ t.castSucc, σ t.succ))
    (hneutral : ∀ t, m t = 2 → S t.succ = S t.castSucc)
    : (Finset.univ.filter fun t => m t = 1 ∧
        ambiguousSource v (S t.castSucc) (σ t.castSucc)).card ≤
      (Finset.univ.filter fun t => m t = 2).card := by
  classical
  let p : Fin (k + 1) → ℤ := fun t => openPotential v (S t) (σ t)
  have hstep : ∀ t : Fin k,
      (if m t = 1 ∧ ambiguousSource v (S t.castSucc) (σ t.castSucc) then (1 : ℤ) else 0)
        ≤ p t.succ - p t.castSucc + (if m t = 2 then 1 else 0) := by
    intro t
    by_cases h0 : m t = 0
    · obtain ⟨hne, hf, hs⟩ := hplus t h0
      have hp : p t.succ = p t.castSucc := by
        change openPotential v (S t.succ) (σ t.succ) = _
        rw [hs, openPotential_insert_fresh v _ _ _ hne hf]
      simp [h0, hp]
    · by_cases h1 : m t = 1
      · obtain ⟨hne, he, hs⟩ := hminus t h1
        have hp : p t.succ = p t.castSucc +
            (if ambiguousSource v (S t.castSucc) (σ t.castSucc) then 1 else 0) := by
          change openPotential v (S t.succ) (σ t.succ) = _
          rw [hs, openPotential_erase v _ _ _ hne he]
        simp only [h1, true_and, hp]
        have h12 : (1 : Fin 3) ≠ 2 := by decide
        simp only [h12, if_false]
        split_ifs <;> omega
      · have h2 : m t = 2 := by
          apply Fin.ext
          have ht := (m t).isLt
          have hn0 : (m t).val ≠ 0 := fun h => h0 (Fin.ext h)
          have hn1 : (m t).val ≠ 1 := fun h => h1 (Fin.ext h)
          omega
        have hp : p t.castSucc - 1 ≤ p t.succ := by
          change openPotential v (S t.castSucc) (σ t.castSucc) - 1 ≤ _
          change _ ≤ openPotential v (S t.succ) (σ t.succ)
          rw [hneutral t h2]
          exact openPotential_jump v _ _ _
        simp only [h1, false_and, if_false, h2, if_true]
        omega
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun t _ => hstep t)
  rw [Finset.sum_add_distrib, sum_step_difference k p] at hh
  have hp0 : p 0 = 0 := by simp [p, openPotential, openVertices, hstart]
  have hpk : p (Fin.last k) = 0 := by simp [p, openPotential, openVertices, hend]
  rw [hp0, hpk] at hh
  simp only [sub_self, zero_add] at hh
  have hleft : (∑ t : Fin k, if m t = 1 ∧
      ambiguousSource v (S t.castSucc) (σ t.castSucc) then (1 : ℤ) else 0) =
      ((Finset.univ.filter fun t => m t = 1 ∧
        ambiguousSource v (S t.castSucc) (σ t.castSucc)).card : ℤ) := by
    simp [Finset.sum_ite]
  have hright : (∑ t : Fin k, if m t = 2 then (1 : ℤ) else 0) =
      ((Finset.univ.filter fun t => m t = 2).card : ℤ) := by
    simp [Finset.sum_ite]
  rw [hleft, hright] at hh
  exact_mod_cast hh

open scoped BigOperators

/-- Binary symbols on selected tree positions, labels on neutral positions,
and a fixed number of extra endpoint labels for ambiguous closing positions. -/
def WalkCode
    (k v s : ℕ)
    : Type := Σ P : Finset (Fin k),
      (↥P → Bool) × (↥(Finset.univ \ P) → Fin v) × (Fin s → Fin v)

/-- All codes with exactly r binary tree slots. -/
noncomputable def codeSet
    (k v r s : ℕ)
    : Finset (WalkCode k v s) :=
  (Finset.univ.powersetCard r).sigma fun P => Finset.univ

/-- If `r + s = k`, the set of codes has size `choose(k,r) 2^r v^{2s}`. -/
theorem codeSet_card
    (k v r s : ℕ)
    (hks : r + s = k)
    : (codeSet k v r s).card = k.choose r * 2 ^ r * v ^ (2 * s) := by
  classical
  unfold codeSet WalkCode
  rw [Finset.card_sigma]
  have hterm : ∀ P ∈ (Finset.univ : Finset (Fin k)).powersetCard r,
      (Finset.univ : Finset ((↥P → Bool) × (↥(Finset.univ \ P) → Fin v) ×
        (Fin s → Fin v))).card = 2 ^ r * v ^ (2 * s) := by
    intro P hP
    have hPc : P.card = r := (Finset.mem_powersetCard.mp hP).2
    have hSc : (Finset.univ \ P).card = s := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), hPc]
      simp
      omega
    have hkr : k - r = s := by omega
    simp [Fintype.card_prod, hPc, hkr, pow_mul, pow_two, mul_pow]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  simp [mul_assoc]

open AnisotropicLocalLaws.WalkShapeCount AnisotropicLocalLaws.NormBound

/-- First-visit normalization fixes the initial label. -/
theorem start_zero
    (k v : ℕ)
    (σ : Fin (k + 1) → Fin v)
    (hσ : σ ∈ walkSet k v)
    : (σ 0).val = 0 := by
  have h := (Finset.mem_filter.mp hσ).2.2.2.1 0
  rw [shape_zero] at h
  exact h.symm

/-- The noninitial first-visit times, equivalently the tree discovery steps
indexed by their destination times. -/
noncomputable def newVertexTimes
    (k v : ℕ)
    (σ : Fin (k + 1) → Fin v)
    : Finset (Fin (k + 1)) :=
  (Finset.univ.filter fun t => firstVisit σ t = t).erase 0

/-- The discovery part of the coding argument has exactly v-1 positions. -/
theorem newVertexTimes_card
    (k v : ℕ)
    (σ : Fin (k + 1) → Fin v)
    (hσ : σ ∈ walkSet k v)
    : (newVertexTimes k v σ).card = v - 1 := by
  classical
  let F : Finset (Fin (k + 1)) := Finset.univ.filter fun t => firstVisit σ t = t
  have himage : F.image σ = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro j
    obtain ⟨t, ht⟩ := (Finset.mem_filter.mp hσ).2.2.1 j
    exact Finset.mem_image.mpr ⟨firstVisit σ t,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, firstVisit_firstVisit σ t⟩,
      (apply_firstVisit σ t).trans ht⟩
  have hinj : Set.InjOn σ F := by
    intro a ha b hb hab
    have hf := firstVisit_congr σ hab
    rw [(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2] at hf
    exact hf
  have hcard : F.card = v := by
    have h := Finset.card_image_iff.mpr hinj
    rw [himage] at h
    simpa using h.symm
  have hz : (0 : Fin (k + 1)) ∈ F := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, firstVisit_zero σ⟩
  change (F.erase 0).card = v - 1
  rw [Finset.card_erase_of_mem hz, hcard]

/-- Every first visit occurs no later than the queried time. -/
theorem firstVisit_le_time
    (k v : ℕ)
    (σ : Fin (k + 1) → Fin v)
    (t : Fin (k + 1))
    : firstVisit σ t ≤ t := by
  exact Finset.min'_le _ _ (by simp)

/-- Step-indexed discovery positions. -/
noncomputable def discoveryTimes
    (k v : ℕ)
    (σ : Fin (k + 1) → Fin v)
    : Finset (Fin k) :=
  Finset.univ.filter fun t => firstVisit σ t.succ = t.succ

/-- The undirected edge at a step. -/
def stepEdge
    (k v : ℕ)
    (σ : Fin (k + 1) → Fin v)
    (t : Fin k)
    : Sym2 (Fin v) := s(σ t.castSucc, σ t.succ)

/-- All positions of an undirected edge. -/
def edgeTimes
    (k v : ℕ)
    (σ : Fin (k + 1) → Fin v)
    (e : Sym2 (Fin v))
    : Finset (Fin k) := Finset.univ.filter fun t => stepEdge k v σ t = e

/-- The earliest occurrence of the same edge other than t, or t if none exists. -/
noncomputable def secondTime
    (k v : ℕ)
    (σ : Fin (k + 1) → Fin v)
    (t : Fin k)
    : Fin k :=
  if h : ((edgeTimes k v σ (stepEdge k v σ t)).erase t).Nonempty then
    ((edgeTimes k v σ (stepEdge k v σ t)).erase t).min' h else t

theorem discoveryTimes_card
    (k v : ℕ)
    (σ : Fin (k + 1) → Fin v)
    (hσ : σ ∈ walkSet k v)
    : (discoveryTimes k v σ).card = v - 1 := by
  classical
  have heq : (discoveryTimes k v σ).image Fin.succ = newVertexTimes k v σ := by
    ext t
    simp only [discoveryTimes, newVertexTimes, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨Fin.succ_ne_zero a, ha⟩
    · rintro ⟨ht0, ht⟩
      obtain ⟨a, rfl⟩ := Fin.exists_succ_eq.mpr ht0
      exact ⟨a, ht, rfl⟩
  have hinj : Function.Injective (Fin.succ : Fin k → Fin (k + 1)) := Fin.succ_injective _
  rw [← newVertexTimes_card k v σ hσ, ← heq, Finset.card_image_of_injective _ hinj]

theorem discovery_time_le_same_edge
    (k v : ℕ)
    (σ : Fin (k + 1) → Fin v)
    (t u : Fin k)
    (ht : t ∈ discoveryTimes k v σ)
    (he : stepEdge k v σ u = stepEdge k v σ t)
    : t ≤ u := by
  have ht' : firstVisit σ t.succ = t.succ := (Finset.mem_filter.mp ht).2
  rcases Sym2.eq_iff.mp he with h | h
  · have hf := firstVisit_congr σ h.2
    have hl := firstVisit_le_time k v σ u.succ
    rw [hf, ht'] at hl
    exact Fin.le_iff_val_le_val.mpr (by simpa using hl)
  · have hf := firstVisit_congr σ h.1
    have hl := firstVisit_le_time k v σ u.castSucc
    rw [hf, ht'] at hl
    exact Fin.le_iff_val_le_val.mpr (by change t.val + 1 ≤ u.val at hl; omega)

theorem discovery_edge_injective
    (k v : ℕ)
    (σ : Fin (k + 1) → Fin v)
    : Set.InjOn (stepEdge k v σ) (discoveryTimes k v σ) := by
  intro t ht u hu he
  exact le_antisymm (discovery_time_le_same_edge k v σ t u ht he.symm)
    (discovery_time_le_same_edge k v σ u t hu he)

theorem secondTime_properties
    (k v : ℕ)
    (σ : Fin (k + 1) → Fin v)
    (hσ : σ ∈ walkSet k v)
    (t : Fin k)
    (ht : t ∈ discoveryTimes k v σ)
    : t < secondTime k v σ t ∧
      stepEdge k v σ (secondTime k v σ t) = stepEdge k v σ t := by
  classical
  have hcard : 2 ≤ (edgeTimes k v σ (stepEdge k v σ t)).card :=
    (Finset.mem_filter.mp hσ).2.2.2.2 t
  have hm : t ∈ edgeTimes k v σ (stepEdge k v σ t) := by simp [edgeTimes]
  have hn : ((edgeTimes k v σ (stepEdge k v σ t)).erase t).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem hm]
    omega
  have hs : secondTime k v σ t ∈ (edgeTimes k v σ (stepEdge k v σ t)).erase t := by
    simp only [secondTime, dif_pos hn]
    exact Finset.min'_mem _ hn
  have hne := (Finset.mem_erase.mp hs).1
  have he := (Finset.mem_filter.mp (Finset.mem_erase.mp hs).2).2
  exact ⟨lt_of_le_of_ne (discovery_time_le_same_edge k v σ t _ ht he) hne.symm, he⟩

/-- First and second tree-edge positions, the slots used by the binary code. -/
noncomputable def treeTimes
    (k v : ℕ)
    (σ : Fin (k + 1) → Fin v)
    : Finset (Fin k) :=
  discoveryTimes k v σ ∪ (discoveryTimes k v σ).image (secondTime k v σ)

theorem treeTimes_card
    (k v : ℕ)
    (σ : Fin (k + 1) → Fin v)
    (hσ : σ ∈ walkSet k v)
    : (treeTimes k v σ).card = 2 * (v - 1) := by
  classical
  have hinj : Set.InjOn (secondTime k v σ) (discoveryTimes k v σ) := by
    intro t ht u hu he
    have h1 := (secondTime_properties k v σ hσ t ht).2
    have h2 := (secondTime_properties k v σ hσ u hu).2
    rw [he, h2] at h1
    exact discovery_edge_injective k v σ ht hu h1.symm
  have hd : Disjoint (discoveryTimes k v σ)
      ((discoveryTimes k v σ).image (secondTime k v σ)) := by
    apply Finset.disjoint_left.mpr
    intro t ht hs
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hs
    have hp := secondTime_properties k v σ hσ u hu
    have heq := discovery_edge_injective k v σ ht hu hp.2
    exact hp.1.ne heq.symm
  unfold treeTimes
  rw [Finset.card_union_of_disjoint hd, Finset.card_image_iff.mpr hinj,
    discoveryTimes_card k v σ hσ]
  omega

/-- Exactly k-2(v-1) slots carry neutral labels. -/
theorem neutralTimes_card
    (k v : ℕ)
    (σ : Fin (k + 1) → Fin v)
    (hσ : σ ∈ walkSet k v)
    : (Finset.univ \ treeTimes k v σ).card = k - 2 * (v - 1) := by
  classical
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), treeTimes_card k v σ hσ]
  simp

/-- A discovery endpoint has not occurred at any previous time. -/
theorem discovery_fresh
    (k v : ℕ)
    (σ : Fin (k + 1) → Fin v)
    (t : Fin k)
    (ht : t ∈ discoveryTimes k v σ)
    (a : Fin (k + 1))
    (ha : a.val ≤ t.val)
    : σ a ≠ σ t.succ := by
  intro heq
  have hf := firstVisit_congr σ heq
  have hl := firstVisit_le_time k v σ a
  rw [hf, (Finset.mem_filter.mp ht).2] at hl
  change t.val + 1 ≤ a.val at hl
  omega

theorem secondTime_injective
    (k v : ℕ)
    (σ : Fin (k + 1) → Fin v)
    (hσ : σ ∈ walkSet k v)
    : Set.InjOn (secondTime k v σ) (discoveryTimes k v σ) := by
  intro t ht u hu he
  have h1 := (secondTime_properties k v σ hσ t ht).2
  have h2 := (secondTime_properties k v σ hσ u hu).2
  rw [he, h2] at h1
  exact discovery_edge_injective k v σ ht hu h1.symm

theorem secondTime_not_discovery
    (k v : ℕ)
    (σ : Fin (k + 1) → Fin v)
    (hσ : σ ∈ walkSet k v)
    (t : Fin k)
    (ht : t ∈ discoveryTimes k v σ)
    : secondTime k v σ t ∉ discoveryTimes k v σ := by
  intro hs
  have hp := secondTime_properties k v σ hσ t ht
  have heq := discovery_edge_injective k v σ hs ht hp.2
  exact hp.1.ne heq.symm

/-- The open discovery edges immediately before time j. -/
noncomputable def activeEdges
    (k v : ℕ)
    (σ : Fin (k + 1) → Fin v)
    (j : ℕ)
    : Finset (Sym2 (Fin v)) :=
  ((discoveryTimes k v σ).filter fun t : Fin k =>
    t.val < j ∧ j ≤ (secondTime k v σ t).val).image (stepEdge k v σ)

theorem activeEdges_mem
    (k v : ℕ)
    (σ : Fin (k + 1) → Fin v)
    (t : Fin k)
    (ht : t ∈ discoveryTimes k v σ)
    (j : ℕ)
    : stepEdge k v σ t ∈ activeEdges k v σ j ↔
      t.val < j ∧ j ≤ (secondTime k v σ t).val := by
  classical
  constructor
  · intro h
    obtain ⟨u, hu, he⟩ := Finset.mem_image.mp h
    obtain ⟨hu, hp⟩ := Finset.mem_filter.mp hu
    have hut := discovery_edge_injective k v σ hu ht he
    rwa [hut] at hp
  · intro hp
    exact Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, hp⟩, rfl⟩

theorem activeEdges_sub_discovery
    (k v : ℕ)
    (σ : Fin (k + 1) → Fin v)
    (j : ℕ)
    : activeEdges k v σ j ⊆ (discoveryTimes k v σ).image (stepEdge k v σ) := by
  classical
  exact Finset.image_subset_image (Finset.filter_subset _ _)

theorem activeEdges_start_end
    (k v : ℕ)
    (σ : Fin (k + 1) → Fin v)
    : activeEdges k v σ 0 = ∅ ∧ activeEdges k v σ k = ∅ := by
  classical
  constructor
  · simp [activeEdges]
  · have h : (discoveryTimes k v σ).filter
        (fun t => t.val < k ∧ k ≤ (secondTime k v σ t).val) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro t ht
      have h := (Finset.mem_filter.mp ht).2.2
      have hh := (secondTime k v σ t).isLt
      omega
    simp [activeEdges, h]

theorem activeEdges_plus
    (k v : ℕ)
    (σ : Fin (k + 1) → Fin v)
    (hσ : σ ∈ walkSet k v)
    (t : Fin k)
    (ht : t ∈ discoveryTimes k v σ)
    : activeEdges k v σ (t.val + 1) = insert (stepEdge k v σ t)
      (activeEdges k v σ t.val) := by
  classical
  ext e
  by_cases hed : e ∈ (discoveryTimes k v σ).image (stepEdge k v σ)
  · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hed
    rw [activeEdges_mem k v σ d hd, Finset.mem_insert,
      activeEdges_mem k v σ d hd]
    have heq : stepEdge k v σ d = stepEdge k v σ t ↔ d = t :=
      ⟨fun h => discovery_edge_injective k v σ hd ht h, fun h => h ▸ rfl⟩
    rw [heq]
    have hs : (secondTime k v σ d).val ≠ t.val := by
      intro h
      have he : secondTime k v σ d = t := Fin.ext h
      exact secondTime_not_discovery k v σ hσ d hd (he ▸ ht)
    have hlt := (secondTime_properties k v σ hσ d hd).1
    change d.val < (secondTime k v σ d).val at hlt
    simp only [Fin.ext_iff]
    omega
  · have h1 : e ∉ activeEdges k v σ (t.val + 1) :=
      fun h => hed (activeEdges_sub_discovery k v σ _ h)
    have h2 : e ∉ activeEdges k v σ t.val :=
      fun h => hed (activeEdges_sub_discovery k v σ _ h)
    have h3 : e ≠ stepEdge k v σ t := by
      intro h
      exact hed (h ▸ Finset.mem_image_of_mem _ ht)
    simp [h1, h2, h3]

theorem activeEdges_minus
    (k v : ℕ)
    (σ : Fin (k + 1) → Fin v)
    (hσ : σ ∈ walkSet k v)
    (d : Fin k)
    (hd : d ∈ discoveryTimes k v σ)
    : activeEdges k v σ ((secondTime k v σ d).val + 1) =
      (activeEdges k v σ (secondTime k v σ d).val).erase
        (stepEdge k v σ (secondTime k v σ d)) := by
  classical
  let t := secondTime k v σ d
  have ht : t ∉ discoveryTimes k v σ := secondTime_not_discovery k v σ hσ d hd
  have hte : stepEdge k v σ t = stepEdge k v σ d :=
    (secondTime_properties k v σ hσ d hd).2
  ext e
  change e ∈ activeEdges k v σ (t.val + 1) ↔
    e ∈ (activeEdges k v σ t.val).erase (stepEdge k v σ t)
  by_cases hed : e ∈ (discoveryTimes k v σ).image (stepEdge k v σ)
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hed
    rw [activeEdges_mem k v σ a ha, Finset.mem_erase,
      activeEdges_mem k v σ a ha, hte]
    have heq : stepEdge k v σ a = stepEdge k v σ d ↔ a = d :=
      ⟨fun h => discovery_edge_injective k v σ ha hd h, fun h => h ▸ rfl⟩
    simp only [ne_eq, heq]
    have hs : secondTime k v σ a = t ↔ a = d :=
      ⟨fun h => secondTime_injective k v σ hσ ha hd h, fun h => h ▸ rfl⟩
    have hna : a.val ≠ t.val := by
      intro h
      exact ht (Fin.ext h ▸ ha)
    have hsd : (secondTime k v σ a).val = t.val ↔ a = d := by
      rw [← Fin.ext_iff]; exact hs
    change (a.val < t.val + 1 ∧ t.val + 1 ≤ (secondTime k v σ a).val) ↔
      a ≠ d ∧ a.val < t.val ∧ t.val ≤ (secondTime k v σ a).val
    omega
  · have h1 : e ∉ activeEdges k v σ (t.val + 1) :=
      fun h => hed (activeEdges_sub_discovery k v σ _ h)
    have h2 : e ∉ activeEdges k v σ t.val :=
      fun h => hed (activeEdges_sub_discovery k v σ _ h)
    simp [h1, h2]

theorem activeEdges_neutral
    (k v : ℕ)
    (σ : Fin (k + 1) → Fin v)
    (t : Fin k)
    (ht : t ∉ treeTimes k v σ)
    : activeEdges k v σ (t.val + 1) = activeEdges k v σ t.val := by
  classical
  ext e
  by_cases hed : e ∈ (discoveryTimes k v σ).image (stepEdge k v σ)
  · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hed
    rw [activeEdges_mem k v σ d hd, activeEdges_mem k v σ d hd]
    have hnd : d.val ≠ t.val := by
      intro h
      apply ht
      exact Finset.mem_union_left _ (Fin.ext h ▸ hd)
    have hns : (secondTime k v σ d).val ≠ t.val := by
      intro h
      apply ht
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨d, hd, Fin.ext h⟩)
    omega
  · have h1 : e ∉ activeEdges k v σ (t.val + 1) :=
      fun h => hed (activeEdges_sub_discovery k v σ _ h)
    have h2 : e ∉ activeEdges k v σ t.val :=
      fun h => hed (activeEdges_sub_discovery k v σ _ h)
    simp [h1, h2]

/-- 0 = discovery, 1 = second tree-edge traversal, 2 = neutral. -/
noncomputable def stepKind
    (k v : ℕ)
    (σ : Fin (k + 1) → Fin v)
    (t : Fin k)
    : Fin 3 := if t ∈ discoveryTimes k v σ then 0 else
      if t ∈ treeTimes k v σ then 1 else 2

theorem stepKind_plus_iff
    (k v : ℕ)
    (σ : Fin (k + 1) → Fin v)
    (t : Fin k)
    : stepKind k v σ t = 0 ↔ t ∈ discoveryTimes k v σ := by
  classical
  unfold stepKind
  split_ifs <;> simp_all

theorem stepKind_neutral_iff
    (k v : ℕ)
    (σ : Fin (k + 1) → Fin v)
    (t : Fin k)
    : stepKind k v σ t = 2 ↔ t ∉ treeTimes k v σ := by
  classical
  have hsub : discoveryTimes k v σ ⊆ treeTimes k v σ :=
    Finset.subset_union_left
  by_cases hd : t ∈ discoveryTimes k v σ
  · have ht := hsub hd
    simp [stepKind, hd, ht]
  · simp [stepKind, hd]

theorem stepKind_minus_iff
    (k v : ℕ)
    (σ : Fin (k + 1) → Fin v)
    (hσ : σ ∈ walkSet k v)
    (t : Fin k)
    : stepKind k v σ t = 1 ↔ ∃ d ∈ discoveryTimes k v σ, secondTime k v σ d = t := by
  classical
  constructor
  · intro hm
    have hn : t ∉ discoveryTimes k v σ := by
      intro hd
      rw [(stepKind_plus_iff k v σ t).mpr hd] at hm
      exact (by decide : (0 : Fin 3) ≠ 1) hm
    have ht : t ∈ treeTimes k v σ := by
      by_contra ht
      rw [(stepKind_neutral_iff k v σ t).mpr ht] at hm
      exact (by decide : (2 : Fin 3) ≠ 1) hm
    exact Finset.mem_image.mp ((Finset.mem_union.mp ht).resolve_left hn)
  · rintro ⟨d, hd, rfl⟩
    have hn := secondTime_not_discovery k v σ hσ d hd
    have ht : secondTime k v σ d ∈ treeTimes k v σ :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hd)
    simp [stepKind, hn, ht]

theorem activeEdges_plus_fields
    (k v : ℕ)
    (σ : Fin (k + 1) → Fin v)
    (hσ : σ ∈ walkSet k v)
    (t : Fin k)
    (ht : stepKind k v σ t = 0)
    : σ t.castSucc ≠ σ t.succ ∧
      σ t.succ ∉ openVertices v (activeEdges k v σ t.val) ∧
      activeEdges k v σ (t.val + 1) =
        insert s(σ t.castSucc, σ t.succ) (activeEdges k v σ t.val) := by
  classical
  have hd := (stepKind_plus_iff k v σ t).mp ht
  refine ⟨discovery_fresh k v σ t hd t.castSucc (by simp), ?_,
    activeEdges_plus k v σ hσ t hd⟩
  intro h
  obtain ⟨e, he, hu⟩ := Finset.mem_biUnion.mp h
  obtain ⟨d, hd', hed⟩ := Finset.mem_image.mp he
  obtain ⟨hd', hdt, hds⟩ := Finset.mem_filter.mp hd'
  rw [← hed] at hu
  rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hu) with h | h
  · exact discovery_fresh k v σ t hd d.castSucc (by simp; omega) h.symm
  · exact discovery_fresh k v σ t hd d.succ (by simp; omega) h.symm

theorem activeEdges_minus_fields
    (k v : ℕ)
    (σ : Fin (k + 1) → Fin v)
    (hσ : σ ∈ walkSet k v)
    (t : Fin k)
    (ht : stepKind k v σ t = 1)
    : σ t.castSucc ≠ σ t.succ ∧
      s(σ t.castSucc, σ t.succ) ∈ activeEdges k v σ t.val ∧
      activeEdges k v σ (t.val + 1) =
        (activeEdges k v σ t.val).erase s(σ t.castSucc, σ t.succ) := by
  classical
  obtain ⟨d, hd, rfl⟩ := (stepKind_minus_iff k v σ hσ t).mp ht
  have hp := secondTime_properties k v σ hσ d hd
  have hn := discovery_fresh k v σ d hd d.castSucc (by simp)
  refine ⟨?_, ?_, activeEdges_minus k v σ hσ d hd⟩
  · intro huw
    rcases Sym2.eq_iff.mp hp.2 with h | h
    · exact hn (h.1.symm.trans (huw.trans h.2))
    · exact hn (h.2.symm.trans (huw.symm.trans h.1))
  · change stepEdge k v σ (secondTime k v σ d) ∈ _
    rw [hp.2, activeEdges_mem k v σ d hd]
    exact ⟨hp.1, le_rfl⟩

/-- The dynamically determined ambiguous closing slots. -/
noncomputable def criticalTimes
    (k v : ℕ)
    (σ : Fin (k + 1) → Fin v)
    : Finset (Fin k) := Finset.univ.filter fun t =>
      stepKind k v σ t = 1 ∧ ambiguousSource v (activeEdges k v σ t.val) (σ t.castSucc)

/-- A normalized surviving walk has at most `k - 2(v - 1)` ambiguous closing positions. -/
theorem criticalTimes_card_le
    (k v : ℕ)
    (σ : Fin (k + 1) → Fin v)
    (hσ : σ ∈ walkSet k v)
    : (criticalTimes k v σ).card ≤ k - 2 * (v - 1) := by
  classical
  have h := ambiguous_count_le_neutral k v σ
    (fun a => activeEdges k v σ a.val) (stepKind k v σ)
    (activeEdges_start_end k v σ).1 (activeEdges_start_end k v σ).2
    (fun t ht => activeEdges_plus_fields k v σ hσ t ht)
    (fun t ht => activeEdges_minus_fields k v σ hσ t ht)
    (fun t ht => activeEdges_neutral k v σ t ((stepKind_neutral_iff k v σ t).mp ht))
  have heq : (Finset.univ.filter fun t => stepKind k v σ t = 2) =
      Finset.univ \ treeTimes k v σ := by
    ext t
    simp [stepKind_neutral_iff]
  rw [heq, neutralTimes_card k v σ hσ] at h
  exact h

/-- A time is its vertex's first visit precisely when every earlier vertex
is different. This makes the plus decoder depend only on its known prefix. -/
theorem firstVisit_self_iff
    (k v : ℕ)
    (σ : Fin (k + 1) → Fin v)
    (a : Fin (k + 1))
    : firstVisit σ a = a ↔ ∀ b : Fin (k + 1), b < a → σ b ≠ σ a := by
  constructor
  · intro hf b hb he
    have h := firstVisit_le_time k v σ b
    rw [firstVisit_congr σ he, hf] at h
    exact (not_le_of_gt hb) h
  · intro hf
    have hl := firstVisit_le_time k v σ a
    by_contra hn
    have ht : firstVisit σ a < a := lt_of_le_of_ne hl hn
    exact hf (firstVisit σ a) ht (apply_firstVisit σ a)

/-- Equal known prefixes and plus symbols determine equal new labels. -/
theorem discovery_label_from_prefix
    (k v : ℕ)
    (σ τ : Fin (k + 1) → Fin v)
    (hσ : σ ∈ walkSet k v)
    (hτ : τ ∈ walkSet k v)
    (t : Fin k)
    (hσt : stepKind k v σ t = 0)
    (hτt : stepKind k v τ t = 0)
    (hp : ∀ a : Fin (k + 1), a.val ≤ t.val → σ a = τ a)
    : σ t.succ = τ t.succ := by
  classical
  have hσf : firstVisit σ t.succ = t.succ :=
    (Finset.mem_filter.mp ((stepKind_plus_iff k v σ t).mp hσt)).2
  have hτf : firstVisit τ t.succ = t.succ :=
    (Finset.mem_filter.mp ((stepKind_plus_iff k v τ t).mp hτt)).2
  apply Fin.ext
  rw [← (Finset.mem_filter.mp hσ).2.2.2.1 t.succ,
    ← (Finset.mem_filter.mp hτ).2.2.2.1 t.succ]
  unfold shape
  rw [hσf, hτf]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases ha : a < t.succ
  · have hap : a.val ≤ t.val := by change a.val < t.val + 1 at ha; omega
    have hfa : firstVisit σ a = a ↔ firstVisit τ a = a := by
      rw [firstVisit_self_iff, firstVisit_self_iff]
      constructor <;> intro h b hb
      · rw [← hp b (by change b.val < a.val at hb; omega), ← hp a hap]
        exact h b hb
      · rw [hp b (by change b.val < a.val at hb; omega), hp a hap]
        exact h b hb
    simp [ha, hfa]
  · simp [ha]

/-- Rank among selected positions is determined by the strict prefix. -/
def positionRank
    (k : ℕ)
    (C : Finset (Fin k))
    (t : Fin k)
    : ℕ := (C.filter fun u => u < t).card

theorem positionRank_lt_card
    (k : ℕ)
    (C : Finset (Fin k))
    (t : Fin k)
    (ht : t ∈ C)
    : positionRank k C t < C.card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro heq
  have h : t ∈ C.filter fun u => u < t := heq.symm ▸ ht
  exact (lt_irrefl t) (Finset.mem_filter.mp h).2

theorem positionRank_injective
    (k : ℕ)
    (C : Finset (Fin k))
    : Set.InjOn (positionRank k C) C := by
  intro a ha b hb heq
  have hlt : ∀ x ∈ C, ∀ y : Fin k, x < y → positionRank k C x < positionRank k C y := by
    intro x hx y hxy
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨?_, ?_⟩
    · intro z hz
      obtain ⟨hz, hzx⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨hz, hzx.trans hxy⟩
    · intro h
      have hxm : x ∈ C.filter fun u => u < y := Finset.mem_filter.mpr ⟨hx, hxy⟩
      have hxn : x ∉ C.filter fun u => u < x := by simp
      exact hxn (h.symm ▸ hxm)
  rcases lt_trichotomy a b with h | h | h
  · exact False.elim ((hlt a ha b h).ne heq)
  · exact h
  · exact False.elim ((hlt b hb a h).ne heq.symm)

/-- Endpoint labels for critical steps, indexed by their dynamically known
rank and padded to the available neutral-slot capacity. -/
noncomputable def criticalLabels
    (k v s : ℕ)
    (σ : Fin (k + 1) → Fin v)
    (i : Fin s)
    : Fin v := if h : ∃ t ∈ criticalTimes k v σ,
      positionRank k (criticalTimes k v σ) t = i.val then σ h.choose.succ else σ 0

theorem criticalLabels_at_rank
    (k v s : ℕ)
    (σ : Fin (k + 1) → Fin v)
    (t : Fin k)
    (ht : t ∈ criticalTimes k v σ)
    (hi : positionRank k (criticalTimes k v σ) t < s)
    : criticalLabels k v s σ ⟨positionRank k (criticalTimes k v σ) t, hi⟩ = σ t.succ := by
  classical
  have he : ∃ u ∈ criticalTimes k v σ,
      positionRank k (criticalTimes k v σ) u = positionRank k (criticalTimes k v σ) t :=
    ⟨t, ht, rfl⟩
  simp only [criticalLabels, dif_pos he]
  have hu := positionRank_injective k (criticalTimes k v σ)
    he.choose_spec.1 ht he.choose_spec.2
  rw [hu]

/-- The deterministic walk encoding. -/
noncomputable def encodeWalk
    (k v : ℕ)
    (σ : Fin (k + 1) → Fin v)
    : WalkCode k v (k - 2 * (v - 1)) :=
  ⟨treeTimes k v σ, (fun t => decide (t.val ∈ discoveryTimes k v σ)),
    (fun t => σ t.val.succ), criticalLabels k v (k - 2 * (v - 1)) σ⟩

/-- Read the primary symbol from the dependent binary-slot code. -/
noncomputable def decodeKind
    (k v s : ℕ)
    (c : WalkCode k v s)
    (t : Fin k)
    : Fin 3 := if h : t ∈ c.1 then if c.2.1 ⟨t, h⟩ then 0 else 1 else 2

/-- Read a neutral endpoint, returning none in a binary slot. -/
noncomputable def decodeNeutral
    (k v s : ℕ)
    (c : WalkCode k v s)
    (t : Fin k)
    : Option (Fin v) := if h : t ∈ Finset.univ \ c.1 then some (c.2.2.1 ⟨t, h⟩) else none

theorem decodeKind_encodeWalk
    (k v : ℕ)
    (σ : Fin (k + 1) → Fin v)
    (t : Fin k)
    : decodeKind k v (k - 2 * (v - 1)) (encodeWalk k v σ) t = stepKind k v σ t := by
  classical
  have hsub : discoveryTimes k v σ ⊆ treeTimes k v σ := Finset.subset_union_left
  by_cases hd : t ∈ discoveryTimes k v σ
  · have ht := hsub hd
    simp [decodeKind, encodeWalk, stepKind, hd, ht]
  · by_cases ht : t ∈ treeTimes k v σ <;>
      simp [decodeKind, encodeWalk, stepKind, hd, ht]

theorem decodeNeutral_encodeWalk
    (k v : ℕ)
    (σ : Fin (k + 1) → Fin v)
    (t : Fin k)
    (ht : stepKind k v σ t = 2)
    : decodeNeutral k v (k - 2 * (v - 1)) (encodeWalk k v σ) t = some (σ t.succ) := by
  classical
  have hn := (stepKind_neutral_iff k v σ t).mp ht
  simp [decodeNeutral, encodeWalk, hn]

/-- The encoding is injective on normalized surviving walks. -/
theorem encodeWalk_injective
    (k v : ℕ)
    : Set.InjOn (encodeWalk k v) (walkSet k v) := by
  classical
  intro σ hσ τ hτ hcode
  let s := k - 2 * (v - 1)
  have hm : ∀ t, stepKind k v σ t = stepKind k v τ t := by
    intro t
    have h := congrArg (fun c => decodeKind k v s c t) hcode
    simpa only [s, decodeKind_encodeWalk] using h
  have hx : criticalLabels k v s σ = criticalLabels k v s τ := by
    exact congrArg (fun c : WalkCode k v s => c.2.2.2) hcode
  have hcapσ := criticalTimes_card_le k v σ hσ
  have hcapτ := criticalTimes_card_le k v τ hτ
  have hi : ∀ j : ℕ, j ≤ k →
      (∀ a : Fin (k + 1), a.val ≤ j → σ a = τ a) ∧
      activeEdges k v σ j = activeEdges k v τ j ∧
      ((criticalTimes k v σ).filter fun u => u.val < j) =
        ((criticalTimes k v τ).filter fun u => u.val < j) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨?_, ?_, ?_⟩
      · intro a ha
        have ha0 : a = 0 := Fin.ext (by simpa using ha)
        rw [ha0]
        apply Fin.ext
        rw [start_zero k v σ hσ, start_zero k v τ hτ]
      · rw [(activeEdges_start_end k v σ).1, (activeEdges_start_end k v τ).1]
      · simp
    | succ j ih =>
      intro hj
      obtain ⟨hp, hA, hC⟩ := ih (by omega)
      let t : Fin k := ⟨j, by omega⟩
      have hu : σ t.castSucc = τ t.castSucc := hp _ le_rfl
      have hct : t ∈ criticalTimes k v σ ↔ t ∈ criticalTimes k v τ := by
        simp only [criticalTimes, Finset.mem_filter, Finset.mem_univ, true_and]
        change (stepKind k v σ t = 1 ∧ ambiguousSource v (activeEdges k v σ j) (σ t.castSucc)) ↔
          (stepKind k v τ t = 1 ∧ ambiguousSource v (activeEdges k v τ j) (τ t.castSucc))
        rw [hm t, hA, hu]
      have hnext : σ t.succ = τ t.succ ∧
          activeEdges k v σ (j + 1) = activeEdges k v τ (j + 1) := by
        by_cases h0 : stepKind k v σ t = 0
        · have h0τ : stepKind k v τ t = 0 := (hm t).symm.trans h0
          have hw := discovery_label_from_prefix k v σ τ hσ hτ t h0 h0τ hp
          refine ⟨hw, ?_⟩
          have h1 := (activeEdges_plus_fields k v σ hσ t h0).2.2
          have h2 := (activeEdges_plus_fields k v τ hτ t h0τ).2.2
          change activeEdges k v σ (t.val + 1) = activeEdges k v τ (t.val + 1)
          rw [h1, h2, hA, hu, hw]
        · by_cases h1 : stepKind k v σ t = 1
          · have h1τ : stepKind k v τ t = 1 := (hm t).symm.trans h1
            obtain ⟨_, heσ, hsσ⟩ := activeEdges_minus_fields k v σ hσ t h1
            obtain ⟨_, heτ, hsτ⟩ := activeEdges_minus_fields k v τ hτ t h1τ
            have hw : σ t.succ = τ t.succ := by
              by_cases hc : ambiguousSource v (activeEdges k v σ j) (σ t.castSucc)
              · have htσ : t ∈ criticalTimes k v σ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, hc⟩
                have htτ : t ∈ criticalTimes k v τ := hct.mp htσ
                have hri : positionRank k (criticalTimes k v σ) t =
                    positionRank k (criticalTimes k v τ) t := by
                  change ((criticalTimes k v σ).filter fun u => u < t).card =
                    ((criticalTimes k v τ).filter fun u => u < t).card
                  simpa only [Fin.lt_def] using congrArg Finset.card hC
                have hbσ : positionRank k (criticalTimes k v σ) t < s :=
                  (positionRank_lt_card k _ t htσ).trans_le hcapσ
                have hbτ : positionRank k (criticalTimes k v τ) t < s :=
                  (positionRank_lt_card k _ t htτ).trans_le hcapτ
                have he : criticalLabels k v s σ ⟨positionRank k (criticalTimes k v σ) t, hbσ⟩ =
                    criticalLabels k v s τ ⟨positionRank k (criticalTimes k v τ) t, hbτ⟩ := by
                  rw [hx]
                  congr 1
                  exact Fin.ext hri
                rwa [criticalLabels_at_rank k v s σ t htσ hbσ,
                  criticalLabels_at_rank k v s τ t htτ hbτ] at he
              · have heτ' : s(σ t.castSucc, τ t.succ) ∈ activeEdges k v σ j := by
                  simpa only [hu, hA] using heτ
                exact nonambiguous_edge_unique v (activeEdges k v σ j)
                  (σ t.castSucc) (σ t.succ) (τ t.succ) heσ heτ' hc
            refine ⟨hw, ?_⟩
            change activeEdges k v σ (t.val + 1) = activeEdges k v τ (t.val + 1)
            rw [hsσ, hsτ, hA, hu, hw]
          · have h2 : stepKind k v σ t = 2 := by
              apply Fin.ext
              have hn0 : (stepKind k v σ t).val ≠ 0 := fun h => h0 (Fin.ext h)
              have hn1 : (stepKind k v σ t).val ≠ 1 := fun h => h1 (Fin.ext h)
              have ht := (stepKind k v σ t).isLt
              omega
            have h2τ : stepKind k v τ t = 2 := (hm t).symm.trans h2
            have hw : σ t.succ = τ t.succ := by
              have h := congrArg (fun c => decodeNeutral k v s c t) hcode
              rw [decodeNeutral_encodeWalk k v σ t h2,
                decodeNeutral_encodeWalk k v τ t h2τ] at h
              exact Option.some.inj h
            refine ⟨hw, ?_⟩
            change activeEdges k v σ (t.val + 1) = activeEdges k v τ (t.val + 1)
            rw [activeEdges_neutral k v σ t ((stepKind_neutral_iff k v σ t).mp h2),
              activeEdges_neutral k v τ t ((stepKind_neutral_iff k v τ t).mp h2τ), hA]
      refine ⟨?_, hnext.2, ?_⟩
      · intro a ha
        by_cases hap : a.val ≤ j
        · exact hp a hap
        · have hav : a.val = j + 1 := by omega
          have hat : a = t.succ := Fin.ext hav
          rw [hat]
          exact hnext.1
      · ext u
        by_cases hup : u.val < j
        · have h : u ∈ ((criticalTimes k v σ).filter fun u => u.val < j) ↔
              u ∈ ((criticalTimes k v τ).filter fun u => u.val < j) := by rw [hC]
          simpa only [Finset.mem_filter, hup, true_and, and_true,
            show u.val < j + 1 from by omega] using h
        · by_cases hue : u.val = j
          · have hut : u = t := Fin.ext hue
            rw [hut]
            simpa only [Finset.mem_filter, show t.val < j + 1 from by change j < j + 1; omega,
              and_true] using hct
          · have hun : ¬ u.val < j + 1 := by omega
            simp only [Finset.mem_filter, hun, and_false]
  funext a
  exact (hi k le_rfl).1 a (by have h := a.isLt; omega)

/-- Normalized surviving walks satisfy
`|W(k,v)| ≤ choose(k,2v - 2) v^{2(k - 2(v - 1))} 2^{2v - 2}` for admissible v. -/
theorem walk_count
    (k v : ℕ)
    (hv : 1 ≤ v)
    (hvk : 2 * (v - 1) ≤ k)
    : (walkSet k v).card ≤ k.choose (2 * v - 2) *
      v ^ (2 * (k - 2 * (v - 1))) * 2 ^ (2 * v - 2) := by
  classical
  let s := k - 2 * (v - 1)
  let F : {σ // σ ∈ walkSet k v} ↪ WalkCode k v s :=
    ⟨fun σ => encodeWalk k v σ.val, fun σ τ h => Subtype.ext
      (encodeWalk_injective k v σ.property τ.property h)⟩
  have hsub : (walkSet k v).attach.map F ⊆ codeSet k v (2 * (v - 1)) s := by
    intro c hc
    obtain ⟨σ, _, rfl⟩ := Finset.mem_map.mp hc
    change encodeWalk k v σ.val ∈ _
    apply Finset.mem_sigma.mpr
    refine ⟨?_, Finset.mem_univ _⟩
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, treeTimes_card k v σ.val σ.property⟩
  have h := Finset.card_le_card hsub
  rw [Finset.card_map, Finset.card_attach,
    codeSet_card k v (2 * (v - 1)) s (by dsimp [s]; omega)] at h
  have he : 2 * (v - 1) = 2 * v - 2 := by omega
  rw [he] at h
  simpa only [s, mul_assoc, mul_comm, mul_left_comm] using h

/-- The ordered-walk count bound holds at every order. -/
theorem walk_count_bound
    (k : ℕ)
    : WalkCountBound k := by
  intro v hv hvk
  exact walk_count k v hv hvk


end AnisotropicLocalLaws.WalkCount
