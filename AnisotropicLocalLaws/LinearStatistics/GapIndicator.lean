import AnisotropicLocalLaws.LinearStatistics.UniformRate

/-! # Indicators for eigenvalue counts above a gap

`gapAbove` is the indicator of the open half-line above a real cut.
`above_lssClass` gives its smoothness and derivative bounds near a separated set.
`sum_above` and `integral_above` identify its eigenvalue sum and measure integral
with the count and mass above the cut.
-/

open MeasureTheory Filter Set Finset Metric
open scoped Matrix Matrix.Norms.L2Operator Topology BigOperators

universe u

namespace AnisotropicLocalLaws

noncomputable def gapAbove (E : ℝ) : ℝ → ℝ := (Ioi E).indicator fun _ => 1

private theorem above_locally_constant {E x : ℝ} (hne : x ≠ E) :
    ∃ a : ℝ, gapAbove E =ᶠ[𝓝 x] fun _ => a := by
  rcases lt_or_gt_of_ne hne with hx | hx
  · refine ⟨0, ?_⟩
    filter_upwards [isOpen_Iio.mem_nhds hx] with y hy
    exact indicator_of_notMem (not_lt.mpr hy.le) _
  · refine ⟨1, ?_⟩
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact indicator_of_mem hy _

/-- The indicator above a cut at distance at least δ from S belongs to the test-function
class on the δ-neighborhood of S, with bound one. -/
theorem above_lssClass {S : Set ℝ} {δ E : ℝ} (hsep : δ ≤ infDist E S) :
    LssClass S δ 1 (gapAbove E) := by
  have hne : ∀ x ∈ thickening δ S, x ≠ E := by
    intro x hx heq
    obtain ⟨y, hy, hd⟩ := mem_thickening_iff.mp hx
    subst x
    exact (not_lt.mpr (hsep.trans (infDist_le_dist_of_mem hy))) hd
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, ha⟩ := above_locally_constant (hne x hx)
    exact (contDiffAt_const.congr_of_eventuallyEq ha).contDiffWithinAt
  · intro x _
    by_cases hx : E < x <;> simp [gapAbove, hx]
  · intro x hx
    obtain ⟨a, ha⟩ := above_locally_constant (hne x hx)
    rw [ha.deriv_eq, deriv_const, abs_zero]
    norm_num
  · intro x hx
    obtain ⟨a, ha⟩ := above_locally_constant (hne x hx)
    have hd : deriv (gapAbove E) =ᶠ[𝓝 x] fun _ => 0 := by simpa using ha.deriv
    rw [hd.deriv_eq, deriv_const, abs_zero]
    norm_num

theorem sum_above {I : Type*} [Fintype I] (eig : I → ℝ) (E : ℝ) :
    ∑ j, gapAbove E (eig j) = ((univ.filter fun j => E < eig j).card : ℝ) := by
  classical
  simp [gapAbove, indicator_apply]

theorem integral_above (μ : Measure ℝ) (E : ℝ) :
    ∫ x, gapAbove E x ∂μ = μ.real (Ioi E) :=
  integral_indicator_one measurableSet_Ioi

end AnisotropicLocalLaws
