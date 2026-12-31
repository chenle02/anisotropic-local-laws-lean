import AnisotropicLocalLaws.Comparison.MomentMatching
import AnisotropicLocalLaws.Dyson.SupportConsistency
import AnisotropicLocalLaws.Examples.TwoToOneEdges
import AnisotropicLocalLaws.Examples.TwoToOneSupport
import AnisotropicLocalLaws.LinearStatistics.HighProbability

/-! # Support data at column-to-row ratio two

`noAtom_detEnds` identifies the interval endpoints when the rest of the support is atomic.
`noAtom_two_detAtoms` and `noAtom_two_ends` compute the atom set and interval endpoints
for identity population, zero deformation, and twice as many columns as rows.
`noAtom_two_edges` and the bulk estimate establish regularity of that interval.
-/

open MeasureTheory Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section OneComponent
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n] [Nonempty p]
  [Nonempty n] {B : Matrix p p ℝ} {A : Matrix n n ℝ}

/-- **One interval component**: if `supp F = s ∪ [l, u]`, `l < u`, and all points of `s` are atoms,
then `detN = 1`, and `detL = l`, `detR = u`. -/
theorem noAtom_detEnds (hB : Bᵀ = B) (hA : Aᵀ = A) {s : Set ℝ} {l u : ℝ} (hlu : l < u)
    (hS : (detLaw B A).support = s ∪ Icc l u) (hs : ∀ g ∈ s, g ∈ detAtoms B A) :
    detN B A = 1 ∧ ∀ k, detL B A k = l ∧ detR B A k = u := by
  have H := detComp_spec hB hA
  have hsub : Icc l u ⊆ (detLaw B A).support := by rw [hS]; exact subset_union_right
  have key : ∀ k, detL B A k = l ∧ detR B A k = u := fun k => by
    have h1 : Icc (detL B A k) (detR B A k) ⊆ Icc l u := fun x hx => by
      have hx' : x ∈ s ∪ Icc l u := by
        rw [← hS, H.2.2]; exact Or.inr (mem_iUnion.mpr ⟨k, hx⟩)
      refine hx'.resolve_left fun hxs => ?_
      rcases H.comp_atom hB hA k (hs x hxs) with h | h
      · exact absurd hx.1 (not_le.mpr h)
      · exact absurd hx.2 (not_le.mpr h)
    have h2 : detL B A k ∈ Icc (detL B A k) (detR B A k) := left_mem_Icc.mpr (H.1 k).le
    have h3 : Icc l u ⊆ Icc (detL B A k) (detR B A k) := by
      rw [← detL_component hB hA k h2]
      exact isPreconnected_Icc.subset_connectedComponentIn (h1 h2) hsub
    exact (Icc_eq_Icc_iff (H.1 k).le).mp (Subset.antisymm h1 h3)
  refine ⟨le_antisymm ?_ ?_, key⟩
  · by_contra hc
    have hjk : (⟨0, by omega⟩ : Fin (detN B A)) < ⟨1, by omega⟩ := by
      rw [Fin.mk_lt_mk]; exact one_pos
    have h := H.2.1 _ _ hjk
    rw [(key _).1, (key _).2] at h
    linarith
  · by_contra hc
    have h0 : detN B A = 0 := by omega
    have hemp : IsEmpty (Fin (detN B A)) := by rw [h0]; infer_instance
    have h1 : (detLaw B A).support = (detAtoms B A : Set ℝ) := by rw [H.2.2, iUnion_of_empty, union_empty]
    exact (Icc_infinite hlu) ((detAtoms B A).finite_toSet.subset (h1 ▸ hsub))

end OneComponent

variable {n : ℕ}

/-- **`detAtoms = {0}`** for `p = 2n`, `A = I`, `B = 0`. -/
theorem noAtom_two_detAtoms (hn : 1 ≤ n) :
    detAtoms (0 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) = {0} := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Fin (2 * n)) := ⟨⟨0, by omega⟩⟩
  ext γ
  rw [mem_detAtoms Matrix.transpose_zero Matrix.transpose_one, Finset.mem_singleton]
  constructor
  · intro h
    by_contra h0
    rw [twoToOne_atom_ne hn h0] at h
    exact lt_irrefl _ h
  · rintro rfl
    rw [twoToOne_atom_zero hn]; norm_num

/-- **`detN = 1`, `detL = (√2 - 1)²`, `detR = (√2 + 1)²`.** -/
theorem noAtom_two_ends (hn : 1 ≤ n) :
    detN (0 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) = 1 ∧
      ∀ k, detL (0 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) k = twoToOneL ∧
        detR (0 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) k = twoToOneU := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Fin (2 * n)) := ⟨⟨0, by omega⟩⟩
  refine noAtom_detEnds Matrix.transpose_zero Matrix.transpose_one (s := (({0} : Finset ℝ) : Set ℝ))
    (by linarith [twoToOne_five_lt]) ?_ fun g hg => ?_
  · have h := twoToOne_supp_eq hn
    rwa [iUnion_const] at h
  · rw [noAtom_two_detAtoms hn]; exact hg

/-- All edges, with the ends `detL`, `detR`, are regular for `τ ≤ 1/2`. -/
theorem noAtom_two_edges (hn : 1 ≤ n) {τ : ℝ} (hτ : τ ≤ 1 / 2)
    (e : Bool × Fin (detN (0 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ))) :
    ∃ he, IsRegularEdge (0 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) τ
      (endPt (detL (0 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ))
        (detR (0 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ)) e) he := by
  obtain ⟨b, k⟩ := e
  obtain ⟨h1, h2⟩ := (noAtom_two_ends hn).2 k
  cases b
  · refine ⟨2 - √2, ?_⟩
    have h := twoToOne_edge_lower hn hτ
    rw [← h1] at h
    exact h
  · refine ⟨2 + √2, ?_⟩
    have h := twoToOne_edge_upper hn hτ
    rw [← h2] at h
    exact h

/-- The component is a regular bulk component for `τ ≤ 5`, `c_{τ,τ'} = τ'/2`. -/
theorem noAtom_two_bulk (hn : 1 ≤ n) {τ : ℝ} (hτ : τ ≤ 5)
    (k : Fin (detN (0 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ))) :
    RegBulk (0 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ)
      (detL (0 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) k)
      (detR (0 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) k) τ
      fun t => t / 2 := by
  obtain ⟨h1, h2⟩ := (noAtom_two_ends hn).2 k
  rw [h1, h2]
  exact twoToOne_regBulk hn hτ

end AnisotropicLocalLaws
