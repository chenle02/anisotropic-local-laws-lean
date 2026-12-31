import AnisotropicLocalLaws.Dyson.SupportDecomposition
import AnisotropicLocalLaws.Eigenvalues.Atoms

/-! # Support data for the deterministic law

`suppInput_detLaw` supplies the support, atom masses, and measure representation
for the deterministic law and its chosen interval components.
It holds for real symmetric A and B with nonempty index types.
-/

open MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator

namespace AnisotropicLocalLaws

section Matrix
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  [Nonempty p] [Nonempty n] {B : Matrix p p ℝ} {A : Matrix n n ℝ}

/-- The deterministic atoms and interval components satisfy `SuppInput`. -/
theorem suppInput_detLaw (hB : Bᵀ = B) (hA : Aᵀ = A) :
    SuppInput hA B (detAtoms B A) (detL B A) (detR B A) :=
  ⟨modelSupp_detLaw hB hA, detLaw_atom_mass hB hA, rep_detLaw hB hA⟩

end Matrix

end AnisotropicLocalLaws
