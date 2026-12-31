import AnisotropicLocalLaws.Comparison.Replacement
import AnisotropicLocalLaws.Comparison.Theorem

/-! # Green function comparison from bounded support laws

`cmpStep_of_bddLaw` obtains uniform one-entry replacement bounds from a bounded support law.
`greenComparison` deduces comparison for matched ensembles on their own probability spaces.
-/


open MeasureTheory Filter Finset ProbabilityTheory

universe u

namespace AnisotropicLocalLaws

variable {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {K : ℝ} {g : ℕ → ℂ → ℝ} {N : ℕ} {S : ℕ → Set ℂ}

/-- A bounded support law gives the two replacement bounds for every interpolating family. -/
theorem cmpStep_of_bddLaw (M : ModelDet p B A (fun n (u : DomLab N S n) => u.1) K)
    (hη : ∀ (n : ℕ) (u : DomLab N S n), (n : ℝ)⁻¹ ≤ u.1.im) (L : BddLaw.{u} p B A g N S) :
    CmpStep.{u} p B A N S := fun _ _ _ _ _ _ _ _ _ F l _ _ _ hε _ hD =>
  ⟨⟨_, cmpStep_S F M hη L l hε hD⟩, ⟨_, cmpStep_Y F M hη L l hε hD⟩⟩

/-- Deterministic model bounds, height at least `1/n`, and a bounded support law imply
uniform Green function comparison. -/
theorem greenComparison (M : ModelDet p B A (fun n (u : DomLab N S n) => u.1) K)
    (hη : ∀ (n : ℕ) (u : DomLab N S n), (n : ℝ)⁻¹ ≤ u.1.im) (L : BddLaw.{u} p B A g N S) :
    GreenComparison.{u} p B A N S :=
  greenComparison_of_step M hη (cmpStep_of_bddLaw M hη L)

end AnisotropicLocalLaws
