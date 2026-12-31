import AnisotropicLocalLaws.Dyson.Representation
import AnisotropicLocalLaws.Edge.AtomSeparation
import AnisotropicLocalLaws.Eigenvalues.OutsideLocation

/-! # Atoms and interval components of the deterministic support

`decomposition_support` separates the support into isolated atoms and finitely many
ordered nondegenerate intervals. `detComp` selects their number and endpoints.
`modelSupp_detLaw` supplies the resulting support data.
`regularModel_detLaw` combines it with norm bounds and regularity of every endpoint.
-/

open MeasureTheory Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section Matrix
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ}

open Classical in
/-- **The set `𝒜` of the atoms of `F`** (`∅` if there are infinitely many, which does not happen for
symmetric `A`, `B`). -/
noncomputable def detAtoms (B : Matrix p p ℝ) (A : Matrix n n ℝ) : Finset ℝ :=
  if h : {γ : ℝ | 0 < (detLaw B A).real {γ}}.Finite then h.toFinset else ∅

/-- `N` intervals `[l_k, u_k]`, nondegenerate and ordered from left to right, that together with the
atoms make up `supp F`. -/
def IsSuppDecomp (B : Matrix p p ℝ) (A : Matrix n n ℝ) {N : ℕ} (l u : Fin N → ℝ) : Prop :=
  (∀ k, l k < u k) ∧ (∀ j k, j < k → u j < l k) ∧
    (detLaw B A).support = (detAtoms B A : Set ℝ) ∪ ⋃ k, Icc (l k) (u k)

variable [Nonempty p] [Nonempty n]

theorem mem_detAtoms (hB : Bᵀ = B) (hA : Aᵀ = A) {γ : ℝ} :
    γ ∈ detAtoms B A ↔ 0 < (detLaw B A).real {γ} := by
  have hBh : (cx B).IsHermitian := real_symmetric_matrix_hermitian B hB
  have h : {γ : ℝ | 0 < (detLaw B A).real {γ}}.Finite :=
    (Set.finite_range hBh.eigenvalues).subset fun g hg =>
      (mem_spectrum_iff_eig hBh g).mp (atom_mem_spectrum hB hA hg)
  rw [detAtoms, dite_eq_left h, Set.Finite.mem_toFinset]
  rfl

/-- The atoms are exactly the eigenvalues of B with multiplicity greater than the rank of A. -/
theorem mem_detAtoms_iff (hB : Bᵀ = B) (hA : Aᵀ = A) {γ : ℝ} :
    γ ∈ detAtoms B A ↔ A.rank < kerDim B γ :=
  (mem_detAtoms hB hA).trans (atom_pos_iff hB hA)

/-- An isolated point of the support of a finite measure has positive mass. -/
theorem isolated_mass_pos {F : Measure ℝ} [IsFiniteMeasure F] {g δ : ℝ} (hδ : 0 < δ)
    (h : Ioo (g - δ) (g + δ) ∩ F.support = {g}) : 0 < F.real {g} := by
  have hg : g ∈ F.support := by
    have : g ∈ Ioo (g - δ) (g + δ) ∩ F.support := by rw [h]; rfl
    exact this.2
  have h1 := (Measure.mem_support_iff_forall g).mp hg (Ioo (g - δ) (g + δ))
    (Ioo_mem_nhds (by linarith) (by linarith))
  have h2 : F (Ioo (g - δ) (g + δ)) ≤ F {g} := by
    refine measure_mono_ae ?_
    filter_upwards [Measure.support_mem_ae (μ := F)] with t ht ht'
    have h3 : t ∈ Ioo (g - δ) (g + δ) ∩ F.support := ⟨ht', ht⟩
    rw [h] at h3
    exact h3
  exact ENNReal.toReal_pos (h1.trans_le h2).ne' (measure_ne_top _ _)

omit [Nonempty p] [Nonempty n] in
/-- `ℝ ∖ supp F` is a finite union of intervals. -/
theorem compl_support_pieces [Nonempty p] [Nonempty n] (hB : Bᵀ = B) (hA : Aᵀ = A) :
    ∃ (κ : Type) (_ : Finite κ) (J : κ → Set ℝ), (∀ i, (J i).OrdConnected) ∧
      (detLaw B A).supportᶜ = ⋃ i, J i := by
  obtain ⟨κ, hκ, K, hK, hD⟩ := domPlus_pieces hB hA
  refine ⟨κ, hκ, fun i => xReal B A '' K i, fun i => ?_, ?_⟩
  · refine ((hK i).isPreconnected.image _ fun t ht => ?_).ordConnected
    have h1 : t ∈ DomPlus B A := by rw [hD]; exact mem_iUnion.mpr ⟨i, ht⟩
    exact (differentiableAt_of_deriv_ne_zero h1.2.ne').continuousAt.continuousWithinAt
  · rw [← (gap_image_bijOn hB hA).image_eq, hD, image_iUnion]

theorem detLaw_support_compact (hB : Bᵀ = B) (hA : Aᵀ = A) :
    IsCompact (detLaw B A).support := by
  obtain ⟨R, hR⟩ := detLaw_compact hB hA
  exact isCompact_Icc.of_isClosed_subset Measure.isClosed_support
    (Measure.support_subset_of_isClosed isClosed_Icc (mem_ae_iff.mpr hR))

/-- For symmetric A and B, the support is the union of finitely many isolated atoms
and ordered nondegenerate compact intervals. Atoms lie outside the intervals and
are eigenvalues of B. -/
theorem decomposition_support (hB : Bᵀ = B) (hA : Aᵀ = A) :
    ∃ (N : ℕ) (l u : Fin N → ℝ), IsSuppDecomp B A l u ∧
      (∀ k, ∀ g ∈ detAtoms B A, g < l k ∨ u k < g) ∧
      ∀ g ∈ detAtoms B A, g ∈ spectrum ℝ B ∧
        ∃ δ > 0, Ioo (g - δ) (g + δ) ∩ (detLaw B A).support = {g} := by
  obtain ⟨κ, hκ, J, hJ, hS⟩ := compl_support_pieces hB hA
  obtain ⟨P, N, l, u, h1, h2, h3, h4, h5⟩ :=
    compact_decomp_atoms (detLaw_support_compact hB hA) hJ hS
  have hiso : ∀ g ∈ detAtoms B A,
      ∃ δ > 0, Ioo (g - δ) (g + δ) ∩ (detLaw B A).support = {g} := fun g hg =>
    atom_isolated hB hA ((mem_detAtoms hB hA).mp hg)
  have hP : P = detAtoms B A := by
    ext g
    constructor
    · intro hg
      obtain ⟨δ, hδ, h⟩ := h5 g hg
      exact (mem_detAtoms hB hA).mpr (isolated_mass_pos hδ h)
    · intro hg
      obtain ⟨δ, hδ, h⟩ := hiso g hg
      have hgS : g ∈ Ioo (g - δ) (g + δ) ∩ (detLaw B A).support := by rw [h]; rfl
      have hgS' := hgS.2
      rw [h3] at hgS'
      rcases hgS' with h6 | h6
      · exact h6
      · obtain ⟨k, hk⟩ := mem_iUnion.mp h6
        have hsub : ∀ t ∈ Icc (l k) (u k), t ∈ Ioo (g - δ) (g + δ) → t = g := fun t ht ht' => by
          have : t ∈ Ioo (g - δ) (g + δ) ∩ (detLaw B A).support :=
            ⟨ht', by rw [h3]; exact Or.inr (mem_iUnion.mpr ⟨k, ht⟩)⟩
          rw [h] at this
          exact this
        exfalso
        rcases hk.2.lt_or_eq with h7 | h7
        · have h8 := hsub (min (u k) (g + δ / 2)) ⟨le_min (h1 k).le (by linarith [hk.1]),
            min_le_left _ _⟩ ⟨lt_min (by linarith) (by linarith),
            (min_le_right _ _).trans_lt (by linarith)⟩
          have : g < min (u k) (g + δ / 2) := lt_min h7 (by linarith)
          linarith
        · have h7' := h1 k
          have h8 := hsub (max (l k) (g - δ / 2)) ⟨le_max_left _ _,
            max_le (h1 k).le (by linarith)⟩ ⟨(by linarith : g - δ < g - δ / 2).trans_le
            (le_max_right _ _), max_lt (by linarith) (by linarith)⟩
          have : max (l k) (g - δ / 2) < g := max_lt (by linarith) (by linarith)
          linarith
  subst hP
  exact ⟨N, l, u, ⟨h1, h2, h3⟩, h4, fun g hg =>
    ⟨atom_mem_spectrum hB hA ((mem_detAtoms hB hA).mp hg), hiso g hg⟩⟩

omit [Nonempty p] [Nonempty n] in
/-- `[l_k, u_k]` is the connected component of `supp F` of each of its points: the intervals of a
decomposition are determined by `F`. -/
theorem IsSuppDecomp.component {N : ℕ} {l u : Fin N → ℝ}
    (H : IsSuppDecomp B A l u) (k : Fin N) {x : ℝ} (hx : x ∈ Icc (l k) (u k)) :
    connectedComponentIn (detLaw B A).support x = Icc (l k) (u k) := by
  obtain ⟨h1, h2, h3⟩ := H
  have hsub : ∀ j, Icc (l j) (u j) ⊆ (detLaw B A).support := fun j t ht => by
    rw [h3]; exact Or.inr (mem_iUnion.mpr ⟨j, ht⟩)
  have hxS := hsub k hx
  refine Subset.antisymm ?_ (isPreconnected_Icc.subset_connectedComponentIn hx (hsub k))
  set P := (detAtoms B A).filter fun g => g ∉ Icc (l k) (u k) with hP
  set R := (P : Set ℝ) ∪ ⋃ j ∈ (Finset.univ.erase k : Finset (Fin N)), Icc (l j) (u j) with hR
  have hRc : IsClosed R :=
    P.finite_toSet.isClosed.union (isClosed_biUnion_finset fun j _ => isClosed_Icc)
  have hdis : Icc (l k) (u k) ∩ R = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro t ⟨ht, ht' | ht'⟩
    · exact (Finset.mem_filter.mp ht').2 ht
    · simp only [mem_iUnion] at ht'
      obtain ⟨j, hj, htj⟩ := ht'
      rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hj) with h | h
      · linarith [h2 j k h, htj.2, ht.1]
      · linarith [h2 k j h, htj.1, ht.2]
  have hcov : (detLaw B A).support ⊆ Icc (l k) (u k) ∪ R := by
    intro t ht
    by_cases htk : t ∈ Icc (l k) (u k)
    · exact Or.inl htk
    · rw [h3] at ht
      rcases ht with ht | ht
      · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨ht, htk⟩))
      · obtain ⟨j, hj⟩ := mem_iUnion.mp ht
        refine Or.inr (Or.inr ?_)
        simp only [mem_iUnion]
        exact ⟨j, Finset.mem_erase.mpr ⟨fun h => htk (h ▸ hj), Finset.mem_univ _⟩, hj⟩
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp
      (isPreconnected_connectedComponentIn (F := (detLaw B A).support) (x := x))
      _ _ isClosed_Icc hRc ((connectedComponentIn_subset _ _).trans hcov)
      (by rw [hdis, inter_empty]) with h | h
  · exact h
  · have : x ∈ Icc (l k) (u k) ∩ R := ⟨hx, h (mem_connectedComponentIn hxS)⟩
    rw [hdis] at this
    exact absurd this (notMem_empty x)

/-! ### The actual components -/

omit [Nonempty p] [Nonempty n] in
open Classical in
/-- The number of components and their ends, in one tuple. -/
noncomputable def detComp (B : Matrix p p ℝ) (A : Matrix n n ℝ) :
    Σ N : ℕ, (Fin N → ℝ) × (Fin N → ℝ) :=
  if h : ∃ c : Σ N : ℕ, (Fin N → ℝ) × (Fin N → ℝ), IsSuppDecomp B A c.2.1 c.2.2 then h.choose
  else ⟨0, fun _ => 0, fun _ => 0⟩

/-- `N_I`: the number of interval components of `supp F`. -/
noncomputable def detN (B : Matrix p p ℝ) (A : Matrix n n ℝ) : ℕ := (detComp B A).1

/-- `l_k`: the left end of the `k`-th interval component of `supp F`. -/
noncomputable def detL (B : Matrix p p ℝ) (A : Matrix n n ℝ) : Fin (detN B A) → ℝ :=
  (detComp B A).2.1

/-- `u_k`: the right end of the `k`-th interval component of `supp F`. -/
noncomputable def detR (B : Matrix p p ℝ) (A : Matrix n n ℝ) : Fin (detN B A) → ℝ :=
  (detComp B A).2.2

theorem detComp_spec (hB : Bᵀ = B) (hA : Aᵀ = A) : IsSuppDecomp B A (detL B A) (detR B A) := by
  obtain ⟨N, l, u, h, -⟩ := decomposition_support hB hA
  have hex : ∃ c : Σ N : ℕ, (Fin N → ℝ) × (Fin N → ℝ), IsSuppDecomp B A c.2.1 c.2.2 :=
    ⟨⟨N, l, u⟩, h⟩
  have key : IsSuppDecomp B A (detComp B A).2.1 (detComp B A).2.2 := by
    rw [detComp, dite_eq_left hex]; exact hex.choose_spec
  exact key

/-- The support is the union of the chosen atoms and interval components. -/
theorem supp_eq_detLaw (hB : Bᵀ = B) (hA : Aᵀ = A) :
    (detLaw B A).support = (detAtoms B A : Set ℝ) ∪ ⋃ k, Icc (detL B A k) (detR B A k) :=
  (detComp_spec hB hA).2.2

/-- `[l_k, u_k]` is a connected component of `supp F`. -/
theorem detL_component (hB : Bᵀ = B) (hA : Aᵀ = A) (k : Fin (detN B A)) {x : ℝ}
    (hx : x ∈ Icc (detL B A k) (detR B A k)) :
    connectedComponentIn (detLaw B A).support x = Icc (detL B A k) (detR B A k) :=
  (detComp_spec hB hA).component k hx

/-- An interval of a decomposition contains no atom. -/
theorem IsSuppDecomp.comp_atom (hB : Bᵀ = B) (hA : Aᵀ = A) {N : ℕ} {l u : Fin N → ℝ}
    (H : IsSuppDecomp B A l u) (k : Fin N) {g : ℝ} (hg : g ∈ detAtoms B A) :
    g < l k ∨ u k < g := by
  by_contra hcon
  rw [not_or, not_lt, not_lt] at hcon
  obtain ⟨δ, hδ, h⟩ := atom_isolated hB hA ((mem_detAtoms hB hA).mp hg)
  have h1 := H.1 k
  have hsub : ∀ t ∈ Icc (l k) (u k), t ∈ Ioo (g - δ) (g + δ) → t = g := fun t ht ht' => by
    have : t ∈ Ioo (g - δ) (g + δ) ∩ (detLaw B A).support :=
      ⟨ht', by rw [H.2.2]; exact Or.inr (mem_iUnion.mpr ⟨k, ht⟩)⟩
    rw [h] at this
    exact this
  rcases hcon.2.lt_or_eq with h7 | h7
  · have h8 := hsub (min (u k) (g + δ / 2)) ⟨le_min h1.le (by linarith [hcon.1]),
      min_le_left _ _⟩ ⟨lt_min (by linarith) (by linarith),
      (min_le_right _ _).trans_lt (by linarith)⟩
    have : g < min (u k) (g + δ / 2) := lt_min h7 (by linarith)
    linarith
  · have h8 := hsub (max (l k) (g - δ / 2)) ⟨le_max_left _ _,
      max_le h1.le (by linarith)⟩ ⟨(by linarith : g - δ < g - δ / 2).trans_le
      (le_max_right _ _), max_lt (by linarith) (by linarith)⟩
    have : max (l k) (g - δ / 2) < g := max_lt (by linarith) (by linarith)
    linarith

/-! ### Support and regularity data -/

/-- The deterministic atoms and interval components satisfy the model support data. -/
theorem modelSupp_detLaw (hB : Bᵀ = B) (hA : Aᵀ = A) :
    ModelSupp hA B (detAtoms B A) (detL B A) (detR B A) := by
  have H := detComp_spec hB hA
  have hoff : ∀ x, OffSupp (detAtoms B A) (detL B A) (detR B A) x →
      x ∉ (detLaw B A).support := fun x hx => by
    rw [H.2.2, mem_union, mem_iUnion, not_or, not_exists, Finset.mem_coe]
    exact hx
  refine ⟨H.2.2, H.1, fun j k hjk => ?_, fun g hg => (mem_detAtoms hB hA).mp hg,
    fun k g hg => H.comp_atom hB hA k hg, fun x hx i => gapD_second hB hA (hoff x hx) i,
    fun x hx => gapD_first hB hA (hoff x hx)⟩
  change Disjoint (Icc _ _) (Icc _ _)
  rw [Set.disjoint_left]
  intro t ht ht'
  rcases lt_or_gt_of_ne hjk with h | h
  · linarith [H.2.1 j k h, ht.2, ht'.1]
  · linarith [H.2.1 k j h, ht.1, ht'.2]

/-- A finite measure carried by the interval components represents
`n⁻¹ Tr A - φ(m(x))` off the support, with mass at most `(p/n²) ∑ a_i²`. -/
theorem rep_detLaw (hB : Bᵀ = B) (hA : Aᵀ = A) :
    ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧
      (∀ᵐ t ∂ν, ∃ k, t ∈ Icc (detL B A k) (detR B A k)) ∧
      ν.real univ ≤ (Fintype.card p : ℝ) / Fintype.card n / Fintype.card n *
        ∑ i, eigList hA i ^ 2 ∧
      ∀ x, OffSupp (detAtoms B A) (detL B A) (detR B A) x →
        phiA (eigList hA) (Fintype.card n)
          ((Fintype.card p : ℝ) / Fintype.card n * stj (detLaw B A) x) =
            (Fintype.card n : ℝ)⁻¹ * A.trace - stj ν x := by
  obtain ⟨ν, hfin, hmass, hν⟩ := h_representation hB hA
  have hS := supp_eq_detLaw hB hA
  refine ⟨ν, hfin, ?_, hmass, fun x hx => nu_real hB hA hν ?_⟩
  · have h1 : ν (detAtoms B A : Set ℝ) = 0 := by
      rw [← Set.biUnion_of_singleton (detAtoms B A : Set ℝ)]
      exact (measure_biUnion_null_iff (detAtoms B A).countable_toSet).mpr fun g hg =>
        nu_atom hB hA hν ((mem_detAtoms hB hA).mp hg)
    filter_upwards [Measure.support_mem_ae (μ := ν), measure_eq_zero_iff_ae_notMem.mp h1]
      with t ht ht'
    have h2 := nu_support_subset hB hA hν ht
    rw [hS] at h2
    exact mem_iUnion.mp (h2.resolve_left ht')
  · rw [hS, mem_union, mem_iUnion, not_or, not_exists, Finset.mem_coe]
    exact hx

/-- If every interval endpoint has regular edge data, the deterministic atoms and
components satisfy `AtomInput` with separation scale `edgeTau τ₀ τ`. -/
theorem atomInput_detLaw (hB : Bᵀ = B) (hA : Aᵀ = A) {τ₀ τ : ℝ}
    (hE : ∀ e : Bool × Fin (detN B A), ∃ he,
      EdgeData B A τ₀ τ (endPt (detL B A) (detR B A) e) he) :
    AtomInput hA B (edgeTau τ₀ τ) (detAtoms B A) (detL B A) (detR B A) := by
  have key : ∀ e : Bool × Fin (detN B A), ∀ g ∈ detAtoms B A,
      edgeTau τ₀ τ < |endPt (detL B A) (detR B A) e - g| := fun e g hg => by
    obtain ⟨he, h⟩ := hE e
    refine edge_atom_separation_detLaw h fun h0 => ?_
    have h1 := (mem_detAtoms hB hA).mp hg
    rw [measureReal_def, h0] at h1
    exact lt_irrefl _ h1
  exact ⟨modelSupp_detLaw hB hA, fun k g hg => ⟨key (false, k) g hg, key (true, k) g hg⟩,
    detLaw_atom_mass hB hA, rep_detLaw hB hA⟩

end Matrix

/-- Bounds on the matrix norms and aspect ratio, together with regularity of every
interval endpoint, give a regular model for the deterministic atoms and components. -/
theorem regularModel_detLaw {p n : ℕ} {B : Matrix (Fin p) (Fin p) ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    {τ₀ τ : ℝ} (hB : Bᵀ = B) (hA : Aᵀ = A) (h0 : 0 < τ₀) (h01 : τ₀ ≤ 1) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hnA : ‖cx A‖ ≤ τ₀⁻¹) (hnB : ‖cx B‖ ≤ τ₀⁻¹) (hy1 : τ₀ ≤ (p : ℝ) / n)
    (hy2 : (p : ℝ) / n ≤ τ₀⁻¹)
    (hreg : ∀ e : Bool × Fin (detN B A), ∃ he,
      IsRegularEdge B A τ (endPt (detL B A) (detR B A) e) he) :
    RegularModel B A τ₀ τ (detAtoms B A) (detL B A) (detR B A) := by
  have hpos := h0.trans_le hy1
  have hp : p ≠ 0 := by rintro rfl; simp at hpos
  have hn : n ≠ 0 := by rintro rfl; simp at hpos
  have : Nonempty (Fin p) := ⟨⟨0, Nat.pos_of_ne_zero hp⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  exact ⟨hB, hA, h0, h01, hτ, hτ1, hnA, hnB, hy1, hy2, supp_eq_detLaw hB hA, hreg⟩

end AnisotropicLocalLaws
