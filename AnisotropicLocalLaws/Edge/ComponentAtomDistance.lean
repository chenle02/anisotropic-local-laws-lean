import AnisotropicLocalLaws.Dyson.SupportDecomposition

/-! # Distances from atoms near regular support components

`edge_near_atom_distance` separates points close to a regular edge from atoms.
`component_atom_distance` separates a support component from atoms when both ends are regular.
-/

open MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator

namespace AnisotropicLocalLaws

/-- Points within a sufficiently small radius of a regular edge stay that radius from every atom. -/
theorem edge_near_atom_distance {p n : Type*} [Fintype p] [Fintype n]
    [DecidableEq p] [DecidableEq n] {B : Matrix p p ℝ} {A : Matrix n n ℝ}
    {τ₀ τ e he τA E γ : ℝ} (H : EdgeData B A τ₀ τ e he)
    (hτA : τA ≤ edgeTau τ₀ τ / 2) (hE : |E - e| ≤ τA)
    (hγ : detLaw B A {γ} ≠ 0) : τA ≤ |E - γ| := by
  have hsep := edge_atom_separation_detLaw H hγ
  have htri : |e - γ| ≤ |E - e| + |E - γ| := by
    have := abs_add_le (e - E) (E - γ)
    rw [sub_add_sub_cancel, abs_sub_comm e E] at this
    exact this
  linarith

/-- A support component with regular endpoints is separated from all deterministic atoms. -/
theorem component_atom_distance {p n : Type*} [Fintype p] [Fintype n]
    [DecidableEq p] [DecidableEq n] {B : Matrix p p ℝ} {A : Matrix n n ℝ}
    {τ₀ τ : ℝ} {k : Fin (detN B A)} {hl hu E γ : ℝ}
    (Hl : EdgeData B A τ₀ τ (detL B A k) hl)
    (Hu : EdgeData B A τ₀ τ (detR B A k) hu)
    (hE : E ∈ Set.Icc (detL B A k) (detR B A k)) (hγ : γ ∈ detAtoms B A) :
    edgeTau τ₀ τ < |E - γ| := by
  obtain ⟨hp, hn⟩ := Hl.nonempty
  have hγ0 : detLaw B A {γ} ≠ 0 := by
    intro h
    have := (mem_detAtoms Hl.symm_B Hl.symm_A).mp hγ
    rw [measureReal_def, h] at this
    exact lt_irrefl _ this
  rcases (detComp_spec Hl.symm_B Hl.symm_A).comp_atom Hl.symm_B Hl.symm_A k hγ with h | h
  · have hs := edge_atom_separation_detLaw Hl hγ0
    rw [abs_of_pos (by linarith : 0 < detL B A k - γ)] at hs
    rw [abs_of_pos (by linarith [hE.1] : 0 < E - γ)]
    linarith [hE.1]
  · have hs := edge_atom_separation_detLaw Hu hγ0
    rw [abs_of_neg (by linarith : detR B A k - γ < 0)] at hs
    rw [abs_of_neg (by linarith [hE.2] : E - γ < 0)]
    linarith [hE.2]

end AnisotropicLocalLaws
