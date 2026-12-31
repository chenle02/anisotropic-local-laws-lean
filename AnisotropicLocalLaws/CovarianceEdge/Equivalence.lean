import AnisotropicLocalLaws.CovarianceEdge.FromLocalRegularity
import AnisotropicLocalLaws.CovarianceEdge.ToLocalRegularity

/-! # Comparison of edge regularity conditions

`ky_local_regular_mono` decreases the local regularity parameter.
`edge_regularity_equivalent` compares local and Knowles–Yin regularity for zero deformation
and a positive semidefinite population, uniformly under norm and aspect bounds.
-/

open Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators Topology

namespace AnisotropicLocalLaws

theorem ky_local_regular_mono {p n : Type*} [Fintype p] [Fintype n]
    [DecidableEq p] [DecidableEq n] {B : Matrix p p ℝ} {A : Matrix n n ℝ}
    {τ τ' e he : ℝ} (H : IsRegularEdge B A τ e he) (hτ : τ' ≤ τ) :
    IsRegularEdge B A τ' e he :=
  { H with
    nhd := fun _ ht => H.nhd ⟨by linarith [ht.1], by linarith [ht.2]⟩
    curv := hτ.trans H.curv }

/-- For zero deformation and a positive semidefinite population, one positive
constant gives both implications between local and Knowles–Yin edge regularity,
uniformly under the stated norm and aspect bounds. -/
theorem edge_regularity_equivalent {τ₀ τ : ℝ} (h0 : 0 < τ₀) (h01 : τ₀ ≤ 1)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    ∃ τ₂ > 0, ∀ (p N : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) (hA : Aᵀ = A),
      A.PosSemidef → ‖A‖ ≤ τ₀⁻¹ → τ₀ ≤ (p : ℝ) / N → (p : ℝ) / N ≤ τ₀⁻¹ →
      (∀ e he, IsRegularEdge (0 : Matrix (Fin p) (Fin p) ℝ) A τ e he →
        KYEdge p hA τ₂ (-1 / he) e) ∧
      (∀ x a, KYEdge p hA τ x a →
        IsRegularEdge (0 : Matrix (Fin p) (Fin p) ℝ) A τ₂ a (-1 / x)) := by
  obtain ⟨τR, hτR, hR⟩ := ky_to_regular_uniform h0 h01 hτ hτ1
  obtain ⟨τK, hτK, hK⟩ := regular_to_ky_uniform h0 h01 hτ hτ1
  refine ⟨min τR τK, lt_min hτR hτK, ?_⟩
  intro p N A hA hP hnorm hyl hyu
  constructor
  · intro e he H
    exact (hK p N A hA hP hnorm hyl hyu e he H).mono (min_le_right _ _)
  · intro x a H
    exact ky_local_regular_mono (hR p N A hA hP hnorm hyl hyu x a H) (min_le_left _ _)

end AnisotropicLocalLaws
