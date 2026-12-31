import AnisotropicLocalLaws.Eigenvalues.AlmostSureLimit
import AnisotropicLocalLaws.LocalLaw.Main

/-! # Widths and smaller parameters for regular edges

`edgeAbs` defines an edge location bound and `edgeSm` a smaller regularity parameter.
`edgeWid` chooses a width valid for both parameters; the associated positivity
lemmas show these choices are positive. `IsRegularEdge.mono_tau` preserves
edge regularity when its parameter decreases.
-/

open MeasureTheory Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator

universe u

namespace AnisotropicLocalLaws

/-- A bound of `|e|` for every regular edge, plus `1`. -/
noncomputable def edgeAbs (τ₀ τ : ℝ) : ℝ :=
  edgeUp τ + τ₀⁻¹ * (2 * edgeL τ₀ τ) + 4 * τ₀⁻¹ ^ 2 + 1

/-- The smaller regularity parameter, with `|e| + 1 ≤ (edgeSm τ₀ τ)⁻¹`. -/
noncomputable def edgeSm (τ₀ τ : ℝ) : ℝ := min τ (edgeAbs τ₀ τ)⁻¹

/-- The width of the window around the edge. -/
noncomputable def edgeWid (τ₀ τ : ℝ) : ℝ := min (edgeTau τ₀ τ) (edgeTau τ₀ (edgeSm τ₀ τ))

section Const
variable {τ₀ τ : ℝ}

theorem edgeAbs_pos (h0 : 0 < τ₀) (hτ : 0 < τ) : 0 < edgeAbs τ₀ τ := by
  have h1 := edgeUp_pos hτ
  have h2 := edgeL_pos h0 hτ
  unfold edgeAbs; positivity

theorem edgeSm_pos (h0 : 0 < τ₀) (hτ : 0 < τ) : 0 < edgeSm τ₀ τ :=
  lt_min hτ (inv_pos.mpr (edgeAbs_pos h0 hτ))

theorem edgeWid_pos (h0 : 0 < τ₀) (hτ : 0 < τ) : 0 < edgeWid τ₀ τ :=
  lt_min (edgeTau_pos h0 hτ) (edgeTau_pos h0 (edgeSm_pos h0 hτ))

end Const

/-- Regularity of an edge with parameter `τ` gives regularity with every `τ₁ ≤ τ`. -/
theorem IsRegularEdge.mono_tau {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
    {B : Matrix p p ℝ} {A : Matrix n n ℝ} {τ τ₁ e he : ℝ} (h : IsRegularEdge B A τ e he)
    (h1 : τ₁ ≤ τ) : IsRegularEdge B A τ₁ e he :=
  { h with
    nhd := (Ioo_subset_Ioo (by linarith) (by linarith)).trans h.nhd
    curv := h1.trans h.curv }

end AnisotropicLocalLaws
