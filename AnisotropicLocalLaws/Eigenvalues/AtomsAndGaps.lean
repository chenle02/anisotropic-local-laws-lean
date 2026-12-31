import AnisotropicLocalLaws.Eigenvalues.Atoms

/-! # Regular deterministic data from a model sequence

`ModelSeq.regularModel` combines the standing matrix and aspect ratio bounds with
a support decomposition and regular component endpoints to construct RegularModel.
-/

open MeasureTheory Filter Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u v

namespace AnisotropicLocalLaws

variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χ : ℕ → ℝ} {τ₀ C4 cχ τ : ℝ}

/-- A support decomposition and regular endpoints, together with a model sequence,
give RegularModel at every positive size. -/
theorem ModelSeq.regularModel (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hτ : 0 < τ) (hτ1 : τ ≤ 1) {n : ℕ}
    (hn : 1 ≤ n) {atoms : Finset ℝ} {ι : Type*} {l u : ι → ℝ}
    (hS : (detLaw (B n) (A n)).support = (atoms : Set ℝ) ∪ ⋃ k, Icc (l k) (u k))
    (hR : ∀ e : Bool × ι, ∃ he, IsRegularEdge (B n) (A n) τ (endPt l u e) he) :
    RegularModel (B n) (A n) τ₀ τ atoms l u := by
  obtain ⟨-, -, y1, y2⟩ := H.at_size hn
  rw [Fintype.card_fin, Fintype.card_fin] at y1 y2
  exact ⟨H.symm_B n, H.symm_A n, H.tau_pos, H.tau_lt.le, hτ, hτ1, H.norm_A n, H.norm_B n, y1, y2,
    hS, hR⟩

end AnisotropicLocalLaws
