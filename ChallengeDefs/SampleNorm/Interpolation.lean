import Mathlib
import ChallengeDefs.Truncation.Matrix

/-! Definitions copied from `AnisotropicLocalLaws.SampleNorm.Interpolation` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Finset ProbabilityTheory

open scoped Matrix Matrix.Norms.L2Operator BigOperators Topology

namespace AnisotropicLocalLaws

section Interp

variable {n p : ℕ}

/-- The entries of `Z₁` at the pairs before `(i₀, j₀)` in lexicographic order, those of `Z₂` at the
other pairs. -/
def interpM (Z₁ Z₂ : Matrix (Fin n) (Fin p) ℝ) (i₀ : Fin n) (j₀ : Fin p) :
    Matrix (Fin n) (Fin p) ℝ :=
  Matrix.of fun a b => if a < i₀ ∨ (a = i₀ ∧ b < j₀) then Z₁ a b else Z₂ a b

end Interp

end AnisotropicLocalLaws
