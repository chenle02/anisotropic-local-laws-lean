import Mathlib
import ChallengeDefs.Eigenvalues.AtomInput
import ChallengeDefs.Eigenvalues.OutsideLocation

/-! Definitions copied from `AnisotropicLocalLaws.Dyson.SupportDecomposition` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Set Topology

open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section Matrix

variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ}

open Classical in
/-- **The set `𝒜` of the atoms of `F`** (`∅` if there are infinitely many, which does not happen for
symmetric `A`, `B`). -/
noncomputable def detAtoms (B : Matrix p p ℝ) (A : Matrix n n ℝ) : Finset ℝ :=
  if h : {γ : ℝ | 0 < (detLaw B A).real {γ}}.Finite then h.toFinset else ∅

/-- `N` intervals `[l_k, u_k]`, nondegenerate and ordered from left to right, that together with the
atoms make up `supp F`. -/
def IsSuppDecomp (B : Matrix p p ℝ) (A : Matrix n n ℝ) {N : ℕ} (l u : Fin N → ℝ) : Prop :=
  (∀ k, l k < u k) ∧ (∀ j k, j < k → u j < l k) ∧
    (detLaw B A).support = (detAtoms B A : Set ℝ) ∪ ⋃ k, Icc (l k) (u k)

variable [Nonempty p] [Nonempty n]

omit [Nonempty p] [Nonempty n] in
open Classical in
/-- The number of components and their ends, in one tuple. -/
noncomputable def detComp (B : Matrix p p ℝ) (A : Matrix n n ℝ) :
    Σ N : ℕ, (Fin N → ℝ) × (Fin N → ℝ) :=
  if h : ∃ c : Σ N : ℕ, (Fin N → ℝ) × (Fin N → ℝ), IsSuppDecomp B A c.2.1 c.2.2 then h.choose
  else ⟨0, fun _ => 0, fun _ => 0⟩

/-- `N_I`: the number of interval components of `supp F`. -/
noncomputable def detN (B : Matrix p p ℝ) (A : Matrix n n ℝ) : ℕ := (detComp B A).1

/-- `l_k`: the left end of the `k`-th interval component of `supp F`. -/
noncomputable def detL (B : Matrix p p ℝ) (A : Matrix n n ℝ) : Fin (detN B A) → ℝ :=
  (detComp B A).2.1

/-- `u_k`: the right end of the `k`-th interval component of `supp F`. -/
noncomputable def detR (B : Matrix p p ℝ) (A : Matrix n n ℝ) : Fin (detN B A) → ℝ :=
  (detComp B A).2.2

end Matrix

end AnisotropicLocalLaws
