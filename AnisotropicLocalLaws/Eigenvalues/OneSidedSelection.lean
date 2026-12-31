import AnisotropicLocalLaws.Eigenvalues.OneSidedAlmostSure
import AnisotropicLocalLaws.LocalLaw.ModelClass

/-! # Uniform selection with a regular extreme edge

`oneSided_select_right` and `oneSided_select_left` turn eventual properties of every
admissible sequence into eventual properties uniform over individual models and edges.
The regular greatest or least support point is required from size two onward.
-/

open MeasureTheory Filter Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

/-- If a property holds eventually along every admissible sequence with a regular greatest
support point from size two onward, it holds eventually uniformly over admissible
models and their greatest support points, under the stated parameter bounds. -/
theorem oneSided_select_right {τ₀ τ C4 cχ : ℝ} {r : ℝ → ℝ → ℕ}
    (h0 : 0 < τ₀) (h02 : τ₀ ≤ 1 / 2) (hC4 : 1 ≤ C4)
    (hc : 0 < cχ) (hc2 : cχ ≤ 1 / 2) (hτ8 : τ ≤ 1 / 8)
    {P : ∀ n, RowModel.{u} n × ℝ → Prop}
    (h : ∀ (s : ∀ n, RowModel.{u} n) (e : ℕ → ℝ),
      (∀ n, ModelAt (s n) τ₀ C4 cχ r) →
      (∀ n, 2 ≤ n → IsGreatest (detLaw (s n).B (s n).A).support (e n) ∧
        ∃ he, IsRegularEdge (s n).B (s n).A τ (e n) he) →
      ∀ᶠ n : ℕ in atTop, P n (s n, e n)) :
    ∀ᶠ n : ℕ in atTop, ∀ T : RowModel.{u} n × ℝ,
      (ModelAt T.1 τ₀ C4 cχ r ∧ (2 ≤ n →
        IsGreatest (detLaw T.1.B T.1.A).support T.2 ∧
        ∃ he, IsRegularEdge T.1.B T.1.A τ T.2 he)) → P n T := by
  have fill : ∀ n, ∃ T : RowModel.{u} n × ℝ, ModelAt T.1 τ₀ C4 cχ r ∧ (2 ≤ n →
      IsGreatest (detLaw T.1.B T.1.A).support T.2 ∧
      ∃ he, IsRegularEdge T.1.B T.1.A τ T.2 he) := by
    intro n
    refine ⟨(colModel n (noAtomP n), (1 + noAtomS n) ^ 2),
      colModel_half_modelAt h0 h02 hC4 hc hc2 r n, fun hn => ?_⟩
    obtain ⟨hp, -, -, -⟩ := noAtomP_ratio hn
    obtain ⟨hs, s1, s2⟩ := noAtomS_spec hn
    exact ⟨(colModel_half_extreme hn).1.1,
      noAtomS n ^ 2 + noAtomS n, noAtom_edge_up (by omega) hp hs s1 s2 hτ8⟩
  refine eventually_forall_of_selection fill (fun s hs => ?_)
  exact h (fun n => (s n).1) (fun n => (s n).2) (fun n => (hs n).1)
    (fun n hn => (hs n).2 hn)

/-- If a property holds eventually along every admissible sequence with a regular least
support point from size two onward, it holds eventually uniformly over admissible
models and their least support points, under the stated parameter bounds. -/
theorem oneSided_select_left {τ₀ τ C4 cχ : ℝ} {r : ℝ → ℝ → ℕ}
    (h0 : 0 < τ₀) (h02 : τ₀ ≤ 1 / 2) (hC4 : 1 ≤ C4)
    (hc : 0 < cχ) (hc2 : cχ ≤ 1 / 2) (hτ8 : τ ≤ 1 / 8)
    {P : ∀ n, RowModel.{u} n × ℝ → Prop}
    (h : ∀ (s : ∀ n, RowModel.{u} n) (e : ℕ → ℝ),
      (∀ n, ModelAt (s n) τ₀ C4 cχ r) →
      (∀ n, 2 ≤ n → IsLeast (detLaw (s n).B (s n).A).support (e n) ∧
        ∃ he, IsRegularEdge (s n).B (s n).A τ (e n) he) →
      ∀ᶠ n : ℕ in atTop, P n (s n, e n)) :
    ∀ᶠ n : ℕ in atTop, ∀ T : RowModel.{u} n × ℝ,
      (ModelAt T.1 τ₀ C4 cχ r ∧ (2 ≤ n →
        IsLeast (detLaw T.1.B T.1.A).support T.2 ∧
        ∃ he, IsRegularEdge T.1.B T.1.A τ T.2 he)) → P n T := by
  have fill : ∀ n, ∃ T : RowModel.{u} n × ℝ, ModelAt T.1 τ₀ C4 cχ r ∧ (2 ≤ n →
      IsLeast (detLaw T.1.B T.1.A).support T.2 ∧
      ∃ he, IsRegularEdge T.1.B T.1.A τ T.2 he) := by
    intro n
    refine ⟨(colModel n (noAtomP n), (1 - noAtomS n) ^ 2),
      colModel_half_modelAt h0 h02 hC4 hc hc2 r n, fun hn => ?_⟩
    obtain ⟨hp, -, -, -⟩ := noAtomP_ratio hn
    obtain ⟨hs, s1, s2⟩ := noAtomS_spec hn
    exact ⟨(colModel_half_extreme hn).2.1,
      noAtomS n ^ 2 - noAtomS n, noAtom_edge_low (by omega) hp hs s1 s2 hτ8⟩
  refine eventually_forall_of_selection fill (fun s hs => ?_)
  exact h (fun n => (s n).1) (fun n => (s n).2) (fun n => (hs n).1)
    (fun n hn => (hs n).2 hn)

end AnisotropicLocalLaws
