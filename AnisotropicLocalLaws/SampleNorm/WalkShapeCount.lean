import AnisotropicLocalLaws.SampleNorm.WalkCountMajorant
import AnisotropicLocalLaws.SampleNorm.WalkTraceExpectation
import AnisotropicLocalLaws.SampleNorm.WalkWeight

/-! # Shapes, labels and weighted walk sums

`card_vertices_le_card_labels_add_one` bounds vertices by edge labels plus one.
`card_filter_shape_le` bounds the number of walks with a fixed first-visit shape.
`walkSet` defines normalized closed walks traversing every used edge at least twice.
`trace_moment_le` bounds an even dilation trace moment under an ordered-walk count hypothesis.
-/

open scoped BigOperators

namespace AnisotropicLocalLaws.WalkShapeCount

section EdgeBound

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The step counts of all labels sum to at most the number of steps: each
step carries at most one label (none for `f t = none`). -/
theorem sum_count_some_le {k : ℕ} (f : Fin k → Option E) :
    ∑ e, (Finset.univ.filter fun t => f t = some e).card ≤ k := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  calc ∑ t : Fin k, ∑ e : E, (if f t = some e then 1 else 0)
      ≤ ∑ _t : Fin k, 1 := by
        refine Finset.sum_le_sum fun t _ => ?_
        rcases h : f t with _ | a
        · simp
        · simp
    _ = k := by simp

/-- If no label is used exactly once, twice the number of used labels is at most k. -/
theorem two_mul_card_labels_le {k : ℕ} (f : Fin k → Option E)
    (h1 : ∀ e, (Finset.univ.filter fun t => f t = some e).card ≠ 1) :
    2 * (Finset.univ.filter fun e =>
      (Finset.univ.filter fun t => f t = some e).card ≠ 0).card ≤ k := by
  set S := Finset.univ.filter fun e => (Finset.univ.filter fun t => f t = some e).card ≠ 0
  calc 2 * S.card = ∑ _e ∈ S, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ e ∈ S, (Finset.univ.filter fun t => f t = some e).card := by
        refine Finset.sum_le_sum fun e he => ?_
        have hne := (Finset.mem_filter.mp he).2
        have := h1 e
        omega
    _ ≤ ∑ e, (Finset.univ.filter fun t => f t = some e).card :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ ≤ k := sum_count_some_le f

end EdgeBound

section TreeBound

variable {ι E : Type*} [DecidableEq ι] [DecidableEq E]

/-- The tree bound along prefixes: the vertices visited up to time `j` number
at most one more than the labels of the first `j` steps. `hsep` says a label
determines its edge well enough that the head of one step lies on every step
with the same label. -/
theorem card_prefix_vertices_le {k : ℕ} (w : Fin (k + 1) → ι) (g : Fin k → E)
    (hsep : ∀ t s : Fin k, g t = g s → w t.succ = w s.castSucc ∨ w t.succ = w s.succ)
    (j : ℕ) (hj : j ≤ k) :
    ((Finset.univ.filter fun t : Fin (k + 1) => t.val ≤ j).image w).card
      ≤ ((Finset.univ.filter fun t : Fin k => t.val < j).image g).card + 1 := by
  induction j with
  | zero =>
    have h0 : (Finset.univ.filter fun t : Fin (k + 1) => t.val ≤ 0) = {0} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Nat.le_zero, Fin.ext_iff, Fin.val_zero]
    have h1 : (Finset.univ.filter fun t : Fin k => t.val < 0) = ∅ := by
      ext t
      simp
    rw [h0, h1, Finset.image_singleton, Finset.card_singleton]
    simp
  | succ j ih =>
    have ih := ih (by omega)
    set A := Finset.univ.filter fun t : Fin (k + 1) => t.val ≤ j
    set B := Finset.univ.filter fun t : Fin k => t.val < j
    have hA : (Finset.univ.filter fun t : Fin (k + 1) => t.val ≤ j + 1)
        = insert (⟨j, by omega⟩ : Fin k).succ A := by
      ext t
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, Fin.val_succ]
      omega
    have hB : (Finset.univ.filter fun t : Fin k => t.val < j + 1)
        = insert (⟨j, by omega⟩ : Fin k) B := by
      ext t
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]
      omega
    rw [hA, hB, Finset.image_insert, Finset.image_insert]
    by_cases hmem : w (⟨j, by omega⟩ : Fin k).succ ∈ A.image w
    · rw [Finset.insert_eq_of_mem hmem]
      exact ih.trans (Nat.add_le_add_right (Finset.card_le_card (Finset.subset_insert _ _)) 1)
    · have hg : g ⟨j, by omega⟩ ∉ B.image g := by
        intro hg
        obtain ⟨s, hs, hgs⟩ := Finset.mem_image.mp hg
        have hsj : s.val < j := (Finset.mem_filter.mp hs).2
        apply hmem
        rcases hsep _ _ hgs.symm with h | h
        · exact Finset.mem_image.mpr ⟨s.castSucc,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩, h.symm⟩
        · exact Finset.mem_image.mpr ⟨s.succ,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩, h.symm⟩
      rw [Finset.card_insert_of_notMem hmem, Finset.card_insert_of_notMem hg]
      omega

/-- A walk has at most one more vertex than distinct step labels if equal labels
force the arriving vertex of either step to be an endpoint of the other. -/
theorem card_vertices_le_card_labels_add_one {k : ℕ} (w : Fin (k + 1) → ι) (g : Fin k → E)
    (hsep : ∀ t s : Fin k, g t = g s → w t.succ = w s.castSucc ∨ w t.succ = w s.succ) :
    (Finset.univ.image w).card ≤ (Finset.univ.image g).card + 1 := by
  have h := card_prefix_vertices_le w g hsep k le_rfl
  have hA : (Finset.univ.filter fun t : Fin (k + 1) => t.val ≤ k) = Finset.univ :=
    Finset.filter_true_of_mem fun t _ => by omega
  have hB : (Finset.univ.filter fun t : Fin k => t.val < k) = Finset.univ :=
    Finset.filter_true_of_mem fun t _ => t.isLt
  rwa [hA, hB] at h

end TreeBound

section Shape

variable {ι : Type*} [DecidableEq ι]

/-- The first time the walk visits the vertex it occupies at time `t`. -/
noncomputable def firstVisit {k : ℕ} (w : Fin (k + 1) → ι) (t : Fin (k + 1)) : Fin (k + 1) :=
  (Finset.univ.filter fun s => w s = w t).min' ⟨t, by simp⟩

/-- The first-visit relabelling of `w`: `shape w t` is the number of distinct
vertices whose first visit precedes the first visit of `w t`, so the `j`-th
new vertex gets label `j`. -/
noncomputable def shape {k : ℕ} (w : Fin (k + 1) → ι) (t : Fin (k + 1)) : ℕ :=
  (Finset.univ.filter fun s => firstVisit w s = s ∧ s < firstVisit w t).card

/-- The walk sits at the same vertex at `firstVisit w t` as at `t`. -/
theorem apply_firstVisit {k : ℕ} (w : Fin (k + 1) → ι) (t : Fin (k + 1)) :
    w (firstVisit w t) = w t := by
  have h := Finset.min'_mem (Finset.univ.filter fun s => w s = w t) ⟨t, by simp⟩
  exact (Finset.mem_filter.mp h).2

/-- `firstVisit` depends only on the vertex. -/
theorem firstVisit_congr {k : ℕ} (w : Fin (k + 1) → ι) {t t' : Fin (k + 1)}
    (h : w t = w t') : firstVisit w t = firstVisit w t' := by
  unfold firstVisit
  congr 1
  · simp only [h]

/-- Two times have the same first visit iff they sit at the same vertex. -/
theorem firstVisit_eq_iff {k : ℕ} (w : Fin (k + 1) → ι) (t t' : Fin (k + 1)) :
    firstVisit w t = firstVisit w t' ↔ w t = w t' := by
  refine ⟨fun h => ?_, firstVisit_congr w⟩
  rw [← apply_firstVisit w t, h, apply_firstVisit w t']

/-- A first visit is its own first visit. -/
theorem firstVisit_firstVisit {k : ℕ} (w : Fin (k + 1) → ι) (t : Fin (k + 1)) :
    firstVisit w (firstVisit w t) = firstVisit w t :=
  firstVisit_congr w (apply_firstVisit w t)

/-- **The shape records exactly the equality pattern of the walk.** -/
theorem shape_eq_iff {k : ℕ} (w : Fin (k + 1) → ι) (t t' : Fin (k + 1)) :
    shape w t = shape w t' ↔ w t = w t' := by
  refine ⟨fun h => ?_, fun h => by unfold shape; rw [firstVisit_congr w h]⟩
  by_contra hne
  rw [← firstVisit_eq_iff] at hne
  have key : ∀ a b : Fin (k + 1), firstVisit w a < firstVisit w b → shape w a < shape w b := by
    intro a b hab
    unfold shape
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).mpr ?_)
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      exact ⟨hs.1, hs.2.trans hab⟩
    · refine ⟨firstVisit w a, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨firstVisit_firstVisit w a, hab⟩
      · simp
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact absurd h (key _ _ hlt).ne
  · exact absurd h (key _ _ hlt).ne'

/-- Shape labels lie in `[0, v)`, `v` the number of distinct vertices. -/
theorem shape_lt_card {k : ℕ} (w : Fin (k + 1) → ι) (t : Fin (k + 1)) :
    shape w t < (Finset.univ.image w).card := by
  have hmem : w t ∈ Finset.univ.image w := Finset.mem_image_of_mem w (Finset.mem_univ t)
  have hle : shape w t ≤ ((Finset.univ.image w).erase (w t)).card := by
    unfold shape
    refine Finset.card_le_card_of_injOn w ?_ ?_
    · intro s hs
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hs
      refine Finset.mem_erase.mpr ⟨fun hst => ?_, Finset.mem_image_of_mem w (Finset.mem_univ s)⟩
      have := firstVisit_congr w hst
      rw [hs.1] at this
      exact absurd hs.2 (by rw [this]; exact lt_irrefl _)
    · intro s hs s' hs' hss
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hs hs'
      rw [← hs.1, ← hs'.1]
      exact firstVisit_congr w hss
  have hpos := Finset.card_erase_of_mem hmem
  have hcard : 0 < (Finset.univ.image w).card := Finset.card_pos.mpr ⟨_, hmem⟩
  omega

/-- **Every walk is its labels composed with its shape**: `w = L ∘ shape w`
for some `L : Fin v → ι`. -/
theorem exists_labels {k : ℕ} (w : Fin (k + 1) → ι) :
    ∃ L : Fin (Finset.univ.image w).card → ι,
      ∀ t, w t = L ⟨shape w t, shape_lt_card w t⟩ := by
  classical
  refine ⟨fun j => if h : ∃ t, shape w t = j.val then w h.choose else w 0, fun t => ?_⟩
  have hex : ∃ t', shape w t' = shape w t := ⟨t, rfl⟩
  simp only [dif_pos hex]
  exact ((shape_eq_iff w _ _).mp hex.choose_spec).symm

end Shape

section LabelCount

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- In a finite set of walks, those with a fixed shape and v distinct vertices
number at most `(number of available vertices)^v`. -/
theorem card_filter_shape_le {k : ℕ} (W : Finset (Fin (k + 1) → ι)) (v : ℕ)
    (σ : Fin (k + 1) → ℕ) :
    ((W.filter fun w => (Finset.univ.image w).card = v).filter fun w => shape w = σ).card
      ≤ Fintype.card ι ^ v := by
  classical
  by_cases hσ : ∀ t, σ t < v
  · let F : (Fin v → ι) → Fin (k + 1) → ι := fun L t => L ⟨σ t, hσ t⟩
    have hsub : ((W.filter fun w => (Finset.univ.image w).card = v).filter
        fun w => shape w = σ) ⊆ Finset.univ.image F := by
      intro w hw
      simp only [Finset.mem_filter] at hw
      obtain ⟨⟨_, hv⟩, hs⟩ := hw
      obtain ⟨L, hL⟩ := exists_labels w
      refine Finset.mem_image.mpr ⟨fun j => L ⟨j.val, hv ▸ j.isLt⟩, Finset.mem_univ _, ?_⟩
      funext t
      rw [hL t]
      simp only [F, hs]
    calc _ ≤ (Finset.univ.image F).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin v → ι)).card := Finset.card_image_le
      _ = Fintype.card ι ^ v := by simp
  · push Not at hσ
    obtain ⟨t, ht⟩ := hσ
    have : ((W.filter fun w => (Finset.univ.image w).card = v).filter
        fun w => shape w = σ) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun w hw hs => ?_
      have h1 := shape_lt_card w t
      rw [hs, (Finset.mem_filter.mp hw).2] at h1
      omega
    simp [this]

/-- Walks with v distinct vertices number at most their number of shapes
times `(number of available vertices)^v`. -/
theorem card_vertexClass_le {k : ℕ} (W : Finset (Fin (k + 1) → ι)) (v : ℕ) :
    (W.filter fun w => (Finset.univ.image w).card = v).card
      ≤ ((W.filter fun w => (Finset.univ.image w).card = v).image shape).card
          * Fintype.card ι ^ v := by
  rw [mul_comm]
  exact Finset.card_le_mul_card_image _ _ fun σ _ => card_filter_shape_le W v σ

end LabelCount

section Assembly

/-- Lowering the edge count in the per-walk weight: with `1 ≤ N q²`,
`(1/N)^e q^{k-2e} ≤ (1/N)^a q^{k-2a}` for `a ≤ e ≤ k/2`. -/
theorem weight_le_of_le {N q : ℝ} (hN : 0 < N) (hq : 0 ≤ q) (hNq : 1 ≤ N * q ^ 2)
    {k a e : ℕ} (hae : a ≤ e) (he : 2 * e ≤ k) :
    (1 / N) ^ e * q ^ (k - 2 * e) ≤ (1 / N) ^ a * q ^ (k - 2 * a) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hae
  have hk : k - 2 * a = (k - 2 * (a + d)) + 2 * d := by omega
  have hNinv : 1 / N ≤ q ^ 2 := by
    rw [div_le_iff₀ hN]
    linarith
  have hd : (1 / N) ^ d ≤ (q ^ 2) ^ d := pow_le_pow_left₀ (by positivity) hNinv d
  rw [hk, pow_add, pow_add, pow_mul]
  have h0 : (0 : ℝ) ≤ (1 / N) ^ a * q ^ (k - 2 * (a + d)) := by positivity
  calc (1 / N) ^ a * (1 / N) ^ d * q ^ (k - 2 * (a + d))
      = ((1 / N) ^ a * q ^ (k - 2 * (a + d))) * (1 / N) ^ d := by ring
    _ ≤ ((1 / N) ^ a * q ^ (k - 2 * (a + d))) * (q ^ 2) ^ d :=
        mul_le_mul_of_nonneg_left hd h0
    _ = (1 / N) ^ a * (q ^ (k - 2 * (a + d)) * (q ^ 2) ^ d) := by ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If each walk has `2e ≤ k` and `v ≤ e + 1`, group its weight by vertex count
and bound it using shape counts and all vertex labellings, assuming `Nq² ≥ 1`. -/
theorem sum_weight_le_sum_shapes {k : ℕ} (W : Finset (Fin (k + 1) → ι))
    (e : (Fin (k + 1) → ι) → ℕ) {N q : ℝ} (hN : 0 < N) (hq : 0 ≤ q)
    (hNq : 1 ≤ N * q ^ 2) (he : ∀ w ∈ W, 2 * e w ≤ k)
    (hve : ∀ w ∈ W, (Finset.univ.image w).card ≤ e w + 1) :
    ∑ w ∈ W, (1 / N) ^ e w * q ^ (k - 2 * e w)
      ≤ ∑ v ∈ Finset.range (k + 2),
          (((W.filter fun w => (Finset.univ.image w).card = v).image shape).card : ℝ)
            * (Fintype.card ι : ℝ) ^ v * ((1 / N) ^ (v - 1) * q ^ (k - 2 * (v - 1))) := by
  have hmaps : ∀ w ∈ W, (Finset.univ.image w).card ∈ Finset.range (k + 2) := by
    intro w _
    have h := (Finset.card_image_le (s := (Finset.univ : Finset (Fin (k + 1)))) (f := w))
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum fun v _ => ?_
  set Wv := W.filter fun w => (Finset.univ.image w).card = v
  have hB : 0 ≤ (1 / N) ^ (v - 1) * q ^ (k - 2 * (v - 1)) := by positivity
  calc ∑ w ∈ Wv, (1 / N) ^ e w * q ^ (k - 2 * e w)
      ≤ ∑ _w ∈ Wv, (1 / N) ^ (v - 1) * q ^ (k - 2 * (v - 1)) := by
        refine Finset.sum_le_sum fun w hw => ?_
        obtain ⟨hwW, hwv⟩ := Finset.mem_filter.mp hw
        have h1 := hve w hwW
        exact weight_le_of_le hN hq hNq (by omega) (he w hwW)
    _ = (Wv.card : ℝ) * ((1 / N) ^ (v - 1) * q ^ (k - 2 * (v - 1))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((Wv.image shape).card : ℝ) * (Fintype.card ι : ℝ) ^ v
          * ((1 / N) ^ (v - 1) * q ^ (k - 2 * (v - 1))) := by
        refine mul_le_mul_of_nonneg_right ?_ hB
        exact_mod_cast card_vertexClass_le W v

end Assembly

section WalkSet

variable {ι : Type*} [DecidableEq ι]

/-- The number of steps of `w` that traverse the UNDIRECTED edge `a`. -/
def undirectedCount {k : ℕ} (w : Fin (k + 1) → ι) (a : Sym2 ι) : ℕ :=
  (Finset.univ.filter fun t : Fin k => s(w t.castSucc, w t.succ) = a).card

/-- `firstVisit` depends only on the equality pattern of the walk. -/
theorem firstVisit_congr_pattern {κ : Type*} [DecidableEq κ] {k : ℕ} (w : Fin (k + 1) → ι)
    (u : Fin (k + 1) → κ) (h : ∀ a b, w a = w b ↔ u a = u b) : firstVisit w = firstVisit u := by
  funext t
  simp only [firstVisit, h]

/-- **The shape depends only on the equality pattern of the walk.** -/
theorem shape_congr_pattern {κ : Type*} [DecidableEq κ] {k : ℕ} (w : Fin (k + 1) → ι)
    (u : Fin (k + 1) → κ) (h : ∀ a b, w a = w b ↔ u a = u b) : shape w = shape u := by
  funext t
  unfold shape
  rw [firstVisit_congr_pattern w u h]

/-- Undirected edge multiplicities depend only on the equality pattern. -/
theorem undirectedCount_congr_pattern {κ : Type*} [DecidableEq κ] {k : ℕ}
    (w : Fin (k + 1) → ι) (u : Fin (k + 1) → κ) (h : ∀ a b, w a = w b ↔ u a = u b)
    (t : Fin k) :
    undirectedCount u s(u t.castSucc, u t.succ) = undirectedCount w s(w t.castSucc, w t.succ) := by
  unfold undirectedCount
  congr 1
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff, h]

/-- The walk starts at its first vertex. -/
theorem firstVisit_zero {k : ℕ} (w : Fin (k + 1) → ι) : firstVisit w 0 = 0 :=
  le_antisymm (Finset.min'_le _ _ (by simp)) (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))

/-- The starting vertex has shape label `0`. -/
theorem shape_zero {k : ℕ} (w : Fin (k + 1) → ι) : shape w 0 = 0 := by
  unfold shape
  rw [firstVisit_zero]
  simp

/-- Closed length-k walks on Fin v that visit every vertex, have first-visit labels,
and traverse each used undirected edge at least twice. -/
noncomputable def walkSet (k v : ℕ) : Finset (Fin (k + 1) → Fin v) :=
  Finset.univ.filter fun σ => σ 0 = σ (Fin.last k) ∧ (∀ j : Fin v, ∃ t, σ t = j) ∧
    (∀ t, shape σ t = (σ t).val) ∧
    ∀ t : Fin k, 2 ≤ undirectedCount σ s(σ t.castSucc, σ t.succ)

/-- The shape of `w` as a walk on `Fin v`, `v` its number of distinct vertices. -/
noncomputable def shapeFin {k : ℕ} (w : Fin (k + 1) → ι) (v : ℕ)
    (hv : (Finset.univ.image w).card = v) : Fin (k + 1) → Fin v :=
  fun t => ⟨shape w t, hv ▸ shape_lt_card w t⟩

theorem shapeFin_eq_iff {k : ℕ} (w : Fin (k + 1) → ι) (v : ℕ)
    (hv : (Finset.univ.image w).card = v) (a b : Fin (k + 1)) :
    w a = w b ↔ shapeFin w v hv a = shapeFin w v hv b := by
  rw [Fin.ext_iff]
  exact (shape_eq_iff w a b).symm

/-- `shapeFin` visits every vertex of `Fin v`. -/
theorem shapeFin_surjective {k : ℕ} (w : Fin (k + 1) → ι) (v : ℕ)
    (hv : (Finset.univ.image w).card = v) (j : Fin v) : ∃ t, shapeFin w v hv t = j := by
  subst hv
  obtain ⟨L, hL⟩ := exists_labels w
  have hsub : Finset.univ.image w
      ⊆ (Finset.univ.image (shapeFin w _ rfl)).image L := by
    intro y hy
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr
      ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ t), (hL t).symm⟩
  have hc := (Finset.card_le_card hsub).trans Finset.card_image_le
  have huniv : Finset.univ.image (shapeFin w _ rfl) = Finset.univ :=
    Finset.eq_univ_of_card _
      (le_antisymm (Finset.card_le_univ _) (by simpa using hc))
  have hj : j ∈ Finset.univ.image (shapeFin w _ rfl) := huniv ▸ Finset.mem_univ j
  obtain ⟨t, -, ht⟩ := Finset.mem_image.mp hj
  exact ⟨t, ht⟩

/-- **The shape of a closed walk that traverses every used undirected edge at
least twice lies in `𝒲(k, v)`.** -/
theorem shapeFin_mem_walkSet {k : ℕ} (w : Fin (k + 1) → ι) (v : ℕ)
    (hv : (Finset.univ.image w).card = v) (hclosed : w 0 = w (Fin.last k))
    (h2 : ∀ t : Fin k, 2 ≤ undirectedCount w s(w t.castSucc, w t.succ)) :
    shapeFin w v hv ∈ walkSet k v := by
  have hpat := shapeFin_eq_iff w v hv
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hpat _ _).mp hclosed,
    shapeFin_surjective w v hv, fun t => ?_, fun t => ?_⟩
  · rw [← shape_congr_pattern w _ hpat]
    rfl
  · rw [undirectedCount_congr_pattern w _ hpat t]
    exact h2 t

end WalkSet

section Dilation

open AnisotropicLocalLaws.WalkExpansion AnisotropicLocalLaws.WalkTraceExpectation

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]

/-- Twice the number of distinct entries used is at most k if none is used once. -/
theorem two_mul_card_edges_le {k : ℕ} (w : Fin (k + 1) → p ⊕ n)
    (h1 : ∀ e, edgeCount w e ≠ 1) : 2 * (edges w).card ≤ k :=
  two_mul_card_labels_le (fun t => entryIndex (w t.castSucc) (w t.succ)) h1

omit [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p] in
/-- Two steps reading the same entry use the same unoriented edge, so the head
of the first is an endpoint of the second. -/
theorem eq_of_entryIndex_eq {x y x' y' : p ⊕ n} {e : n × p}
    (h : entryIndex x y = some e) (h' : entryIndex x' y' = some e) : y = x' ∨ y = y' := by
  cases x <;> cases y <;> cases x' <;> cases y' <;> simp_all [entryIndex] <;>
    obtain ⟨rfl, rfl⟩ := h' <;> simp_all

omit [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p] in
/-- Two steps reading the same entry traverse the same undirected edge. -/
theorem sym2_eq_of_entryIndex_eq {x y x' y' : p ⊕ n} {e : n × p}
    (h : entryIndex x y = some e) (h' : entryIndex x' y' = some e) : s(x, y) = s(x', y') := by
  cases x <;> cases y <;> cases x' <;> cases y' <;> simp only [entryIndex, reduceCtorEq] at h h' <;>
    rw [← h] at h' <;> simp only [Option.some.injEq, Prod.mk.injEq] at h' <;>
    obtain ⟨rfl, rfl⟩ := h' <;> first | rfl | exact Sym2.eq_swap

/-- An alternating walk has at most one more distinct vertex than distinct entries. -/
theorem card_vertices_le_card_edges_add_one {k : ℕ} (w : Fin (k + 1) → p ⊕ n)
    (hc : ∀ t : Fin k, Crosses (w t.castSucc) (w t.succ)) :
    (Finset.univ.image w).card ≤ (edges w).card + 1 := by
  set g : Fin k → Option (n × p) := fun t => entryIndex (w t.castSucc) (w t.succ) with hg
  have hsome : ∀ t, ∃ e, g t = some e := fun t =>
    Option.ne_none_iff_exists'.mp ((entryIndex_ne_none_iff _ _).mpr (hc t))
  have hsep : ∀ t s : Fin k, g t = g s → w t.succ = w s.castSucc ∨ w t.succ = w s.succ := by
    intro t s hts
    obtain ⟨e, he⟩ := hsome t
    exact eq_of_entryIndex_eq he (hts.symm.trans he)
  have himg : Finset.univ.image g = (edges w).image some := by
    ext a
    rw [Finset.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨t, -, rfl⟩
      obtain ⟨e, he⟩ := hsome t
      refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, he.symm⟩
      exact Finset.card_ne_zero.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
    · rintro ⟨e, he, rfl⟩
      obtain ⟨t, ht⟩ := Finset.card_ne_zero.mp (Finset.mem_filter.mp he).2
      exact ⟨t, Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩
  have h := card_vertices_le_card_labels_add_one w g hsep
  rwa [himg, Finset.card_image_of_injective _ (Option.some_injective _)] at h

/-- For surviving walks, twice the number of distinct entries is at most k. -/
theorem survives_two_mul_card_edges_le {k : ℕ} {w : Fin (k + 1) → p ⊕ n}
    (hw : w ∈ survivingWalks n p k) : 2 * (edges w).card ≤ k :=
  two_mul_card_edges_le w (Finset.mem_filter.mp hw).2.2.2

/-- A surviving walk has at most one more vertex than distinct entries. -/
theorem survives_card_vertices_le {k : ℕ} {w : Fin (k + 1) → p ⊕ n}
    (hw : w ∈ survivingWalks n p k) : (Finset.univ.image w).card ≤ (edges w).card + 1 :=
  card_vertices_le_card_edges_add_one w (Finset.mem_filter.mp hw).2.2.1

/-- `2(v - 1) ≤ k` on `survivingWalks`: the defect `s = k - 2v + 2` is
nonnegative. -/
theorem survives_two_mul_vertices_le {k : ℕ} {w : Fin (k + 1) → p ⊕ n}
    (hw : w ∈ survivingWalks n p k) : 2 * ((Finset.univ.image w).card - 1) ≤ k := by
  have h1 := survives_two_mul_card_edges_le hw
  have h2 := survives_card_vertices_le hw
  omega

/-- A surviving walk traverses every undirected edge it uses at least twice:
the step `t` reads an entry `e`, `edgeCount w e ≥ 2`, and every step reading `e`
traverses the undirected edge of step `t`. -/
theorem survives_two_le_undirectedCount {k : ℕ} {w : Fin (k + 1) → p ⊕ n}
    (hw : w ∈ survivingWalks n p k) (t : Fin k) :
    2 ≤ undirectedCount w s(w t.castSucc, w t.succ) := by
  have hs := (Finset.mem_filter.mp hw).2
  obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp
    ((entryIndex_ne_none_iff _ _).mpr (hs.2.1 t))
  have hne0 : edgeCount w e ≠ 0 :=
    Finset.card_ne_zero.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
  have hne1 := hs.2.2 e
  have hle : edgeCount w e ≤ undirectedCount w s(w t.castSucc, w t.succ) := by
    refine Finset.card_le_card fun s hsm => ?_
    have hse := (Finset.mem_filter.mp hsm).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, sym2_eq_of_entryIndex_eq hse he⟩
  omega

variable (n p) in
/-- The number of first-visit shapes of surviving walks of length `k` with
`v` distinct vertices. -/
noncomputable def shapeCount (k v : ℕ) : ℕ :=
  (((survivingWalks n p k).filter fun w => (Finset.univ.image w).card = v).image shape).card

/-- The number of shapes of surviving walks with v vertices is at most `|walkSet k v|`. -/
theorem shapeCount_le_card_walkSet (k v : ℕ) : shapeCount n p k v ≤ (walkSet k v).card := by
  unfold shapeCount
  refine (Finset.card_le_card (t := (walkSet k v).image fun σ t => (σ t).val) ?_).trans
    Finset.card_image_le
  intro σ hσ
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hσ
  obtain ⟨hws, hv⟩ := Finset.mem_filter.mp hw
  refine Finset.mem_image.mpr ⟨shapeFin w v hv, ?_, rfl⟩
  exact shapeFin_mem_walkSet w v hv (Finset.mem_filter.mp hws).2.1
    (survives_two_le_undirectedCount hws)

/-- Bound the sum of surviving walk weights by shape counts, vertex labellings
and the weights with edge count reduced to v - 1. -/
theorem sum_surviving_weight_le_sum_shapes (k : ℕ) {N q : ℝ} (hN : 0 < N) (hq : 0 ≤ q)
    (hNq : 1 ≤ N * q ^ 2) :
    ∑ w ∈ survivingWalks n p k, (1 / N) ^ (edges w).card * q ^ (k - 2 * (edges w).card)
      ≤ ∑ v ∈ Finset.range (k + 2), (shapeCount n p k v : ℝ)
          * ((Fintype.card p + Fintype.card n : ℕ) : ℝ) ^ v
          * ((1 / N) ^ (v - 1) * q ^ (k - 2 * (v - 1))) := by
  have h := sum_weight_le_sum_shapes (survivingWalks n p k) (fun w => (edges w).card) hN hq hNq
    (fun w hw => survives_two_mul_card_edges_le hw) (fun w hw => survives_card_vertices_le hw)
  simpa only [Fintype.card_sum, shapeCount] using h

/-- Outside `1 ≤ v`, `2(v - 1) ≤ k` there are no surviving walks, hence no
shapes. -/
theorem shapeCount_eq_zero {k v : ℕ} (hv : ¬ (1 ≤ v ∧ 2 * (v - 1) ≤ k)) :
    shapeCount n p k v = 0 := by
  unfold shapeCount
  rw [Finset.card_eq_zero, Finset.image_eq_empty, Finset.filter_eq_empty_iff]
  intro w hw hcard
  apply hv
  have h2 := survives_two_mul_vertices_le hw
  have hpos : 0 < (Finset.univ.image w).card :=
    Finset.card_pos.mpr ⟨w 0, Finset.mem_image_of_mem w (Finset.mem_univ 0)⟩
  rw [hcard] at h2 hpos
  exact ⟨hpos, h2⟩

/-- For even k, a bound on the number of shapes gives the geometric majorant
`N₀(2√Casp)^k ∑_{s ≤ k}(k³q)^s` for the surviving walk weight sum. -/
theorem sum_surviving_weight_le_geometric {k m : ℕ} (hkm : k = 2 * m) {N q Casp : ℝ}
    (hN : 0 < N) (hq : 0 < q) (hNq : 1 ≤ N * q ^ 2)
    (hasp : ((Fintype.card p + Fintype.card n : ℕ) : ℝ) / N ≤ Casp) (hasp1 : 1 ≤ Casp)
    (hcount : ∀ v, 1 ≤ v → 2 * (v - 1) ≤ k →
      shapeCount n p k v ≤ k.choose (2 * v - 2) * v ^ (2 * (k - 2 * (v - 1))) * 2 ^ (2 * v - 2)) :
    ∑ w ∈ survivingWalks n p k, (1 / N) ^ (edges w).card * q ^ (k - 2 * (edges w).card)
      ≤ ((Fintype.card p + Fintype.card n : ℕ) : ℝ) * (2 * Real.sqrt Casp) ^ k
          * ∑ s ∈ Finset.range (k + 1), ((k : ℝ) ^ 3 * q) ^ s := by
  set N₀ : ℝ := ((Fintype.card p + Fintype.card n : ℕ) : ℝ) with hN₀def
  have hN₀ : 0 ≤ N₀ := by positivity
  have hCasp : 0 ≤ Casp := by linarith
  set x : ℝ := (k : ℝ) ^ 3 * q with hx
  have hx0 : 0 ≤ x := by positivity
  set M : ℝ := N₀ * (2 * Real.sqrt Casp) ^ k with hM
  have hM0 : 0 ≤ M := by positivity
  refine (sum_surviving_weight_le_sum_shapes k hN hq.le hNq).trans ?_
  have hterm : ∀ v ∈ Finset.range (k + 2),
      (shapeCount n p k v : ℝ) * N₀ ^ v * ((1 / N) ^ (v - 1) * q ^ (k - 2 * (v - 1)))
        ≤ if 1 ≤ v ∧ 2 * (v - 1) ≤ k then M * x ^ (k - 2 * (v - 1)) else 0 := by
    intro v _
    by_cases hv : 1 ≤ v ∧ 2 * (v - 1) ≤ k
    · rw [if_pos hv]
      obtain ⟨hv1, hvk⟩ := hv
      obtain ⟨a, rfl⟩ : ∃ a, v = a + 1 := ⟨v - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at hvk ⊢
      set c := k - 2 * a with hc
      have hw := AnisotropicLocalLaws.WalkWeight.walk_weight_bound N₀ N q Casp a 0 c m hN₀ hN hq hasp
        hasp1 hNq (by omega)
      simp only [Nat.add_zero, Nat.mul_zero, Nat.zero_add] at hw
      have hcnt : (shapeCount n p k (a + 1) : ℝ) ≤ 2 ^ k * (k : ℝ) ^ (3 * c) := by
        have h1 : (shapeCount n p k (a + 1) : ℝ)
            ≤ (k.choose (2 * (a + 1) - 2) : ℝ) * ((a + 1 : ℕ) : ℝ) ^ (2 * c)
              * 2 ^ (2 * (a + 1) - 2) := by
          have := hcount (a + 1) hv1 (by simpa using hvk)
          simp only [Nat.add_sub_cancel] at this
          exact_mod_cast this
        exact h1.trans (AnisotropicLocalLaws.WalkCountMajorant.walk_count_majorant k (a + 1) c hv1
          (by omega))
      have hwt : N₀ ^ (a + 1) * ((1 / N) ^ a * q ^ c) = N₀ ^ (a + 1) * (N ^ a)⁻¹ * q ^ c := by
        rw [one_div, inv_pow]
        ring
      have hassm := AnisotropicLocalLaws.WalkCountMajorant.assembled_term N₀ Casp q k m c hCasp
      rw [← hkm] at hassm
      calc (shapeCount n p k (a + 1) : ℝ) * N₀ ^ (a + 1) * ((1 / N) ^ a * q ^ c)
          = (shapeCount n p k (a + 1) : ℝ) * (N₀ ^ (a + 1) * (N ^ a)⁻¹ * q ^ c) := by
            rw [mul_assoc, hwt]
        _ ≤ (2 ^ k * (k : ℝ) ^ (3 * c)) * (N₀ * Casp ^ m * q ^ c) :=
            mul_le_mul hcnt hw (by positivity) (by positivity)
        _ = M * x ^ c := by rw [hassm]
    · rw [if_neg hv, shapeCount_eq_zero hv]
      simp
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hM0
  set V := (Finset.range (k + 2)).filter fun v => 1 ≤ v ∧ 2 * (v - 1) ≤ k
  have hinj : Set.InjOn (fun v => k - 2 * (v - 1)) V := by
    intro v hv v' hv' h
    simp only [V, Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hv hv' h
    omega
  rw [← Finset.sum_image (f := fun s => x ^ s) hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun s _ _ => pow_nonneg hx0 s
  intro s hs
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hs
  exact Finset.mem_range.mpr (by omega)

open MeasureTheory ProbabilityTheory AnisotropicLocalLaws.SampleDilation in
/-- Independent measurable centred entries bounded by q, with second moments at most 1/N,
give `‖E Tr H^k‖ ≤ 2N₀(2√Casp)^k` for even k, assuming the ordered-walk bound,
`Nq² ≥ 1`, `N₀/N ≤ Casp`, `Casp ≥ 1` and `k³q ≤ 1/2`. -/
theorem trace_moment_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (x : n × p → Ω → ℝ) (hind : iIndepFun x μ)
    (hmeas : ∀ e, Measurable (x e)) (hcent : ∀ e, ∫ ω, x e ω ∂μ = 0)
    {k m : ℕ} (hkm : k = 2 * m) {N q Casp : ℝ} (hN : 0 < N) (hq : 0 < q)
    (hNq : 1 ≤ N * q ^ 2) (hb : ∀ e, ∀ᵐ ω ∂μ, |x e ω| ≤ q)
    (hvar : ∀ e, ∫ ω, x e ω ^ 2 ∂μ ≤ 1 / N)
    (hasp : ((Fintype.card p + Fintype.card n : ℕ) : ℝ) / N ≤ Casp) (hasp1 : 1 ≤ Casp)
    (hcount : ∀ v, 1 ≤ v → 2 * (v - 1) ≤ k →
      (walkSet k v).card ≤ k.choose (2 * v - 2) * v ^ (2 * (k - 2 * (v - 1))) * 2 ^ (2 * v - 2))
    (hx : (k : ℝ) ^ 3 * q ≤ 1 / 2) :
    ‖∫ ω, Matrix.trace (dilation (realSample fun e => x e ω) ^ k) ∂μ‖
      ≤ 2 * (((Fintype.card p + Fintype.card n : ℕ) : ℝ) * (2 * Real.sqrt Casp) ^ k) :=
  (AnisotropicLocalLaws.WalkCountMajorant.trace_moment_display (norm_nonneg _) (by positivity)
    (by positivity) hx
    ((norm_integral_trace_pow_le x hind hmeas hcent q N hb hvar k).trans
      (sum_surviving_weight_le_geometric hkm hN hq hNq hasp hasp1 fun v hv1 hvk =>
        (shapeCount_le_card_walkSet k v).trans (hcount v hv1 hvk)))).2

end Dilation

section Witness

open MeasureTheory ProbabilityTheory AnisotropicLocalLaws.SampleDilation AnisotropicLocalLaws.WalkExpansion

/-- A fair coin on `Bool`. -/
noncomputable def coin : Measure Bool :=
  (2⁻¹ : ENNReal) • (Measure.dirac true + Measure.dirac false)

instance : IsProbabilityMeasure coin := by
  constructor
  simp only [coin, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
  rw [one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

theorem integral_coin (f : Bool → ℝ) : ∫ ω, f ω ∂coin = (f true + f false) / 2 := by
  rw [coin, integral_smul_measure, integral_add_measure Integrable.of_finite
    Integrable.of_finite, integral_dirac, integral_dirac]
  simp [ENNReal.toReal_inv]
  ring

end Witness

end AnisotropicLocalLaws.WalkShapeCount
