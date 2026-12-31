import Mathlib.Analysis.InnerProductSpace.PiL2
import AnisotropicLocalLaws.Comparison.UniformEntries

/-! # Bilinear forms in the standard basis

`bilin_basisFun` shows that the bilinear form of a complex matrix on two
real standard basis vectors equals the corresponding matrix entry.
-/

open MeasureTheory Filter Finset
open scoped BigOperators Matrix

namespace AnisotropicLocalLaws

section Max
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {U : ℕ → Type*}

variable {I : ℕ → Type*} [∀ n, Fintype (I n)] {K : ∀ n, U n → Ω n → Matrix (I n) (I n) ℂ}
  {ζ : ∀ n, U n → Ω n → ℝ}

/-- The bilinear form on two standard basis vectors equals the corresponding matrix entry. -/
theorem bilin_basisFun {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (i j : ι) :
    (fun a => (((EuclideanSpace.basisFun ι ℝ) i a : ℝ) : ℂ)) ⬝ᵥ
      M.mulVec (fun a => (((EuclideanSpace.basisFun ι ℝ) j a : ℝ) : ℂ)) = M i j := by
  have hc : ∀ c : ι, (fun d => (((EuclideanSpace.basisFun ι ℝ) c d : ℝ) : ℂ)) = Pi.single c 1 := by
    intro c; ext d
    by_cases hd : d = c
    · subst hd; simp
    · simp [hd]
  rw [hc i, hc j]
  simp

end Max

end AnisotropicLocalLaws
