import Mathlib
import ChallengeDefs.Eigenvalues.NearAtoms
import ChallengeDefs.Eigenvalues.OutsideLocation
import ChallengeDefs.LocalLaw.BulkDomain
import ChallengeDefs.Stieltjes.ClassicalLocation

/-! Definitions copied from `AnisotropicLocalLaws.Eigenvalues.Atoms` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Set

open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u v

namespace AnisotropicLocalLaws

section Supp

variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]

/-- Support decomposition and scalar denominator bounds, the atom mass formula,
and an integral representation of the scalar correction by a finite measure
carried by the interval components with a specified mass bound. -/
structure SuppInput {A : Matrix n n ℝ} (hA : Aᵀ = A) (B : Matrix p p ℝ) (atoms : Finset ℝ) {ι : Type*}
    (l u : ι → ℝ) : Prop where
  supp : ModelSupp hA B atoms l u
  R1 : ∀ E : ℝ, (detLaw B A).real {E} =
    (Fintype.card p : ℝ)⁻¹ * max ((kerDim B E : ℝ) - A.rank) 0
  rep : ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ (∀ᵐ t ∂ν, ∃ k, t ∈ Icc (l k) (u k)) ∧
    ν.real univ ≤ (Fintype.card p : ℝ) / Fintype.card n / Fintype.card n *
      ∑ i, eigList hA i ^ 2 ∧
    ∀ x, OffSupp atoms l u x → phiA (eigList hA) (Fintype.card n)
      ((Fintype.card p : ℝ) / Fintype.card n * stj (detLaw B A) x) =
        (Fintype.card n : ℝ)⁻¹ * A.trace - stj ν x

end Supp

/-- The atom isolation radius `rigGap τ₀ (edgeTau τ₀ τ)`. -/
noncomputable def rigCA (τ₀ τ : ℝ) : ℝ := rigGap τ₀ (edgeTau τ₀ τ)

end AnisotropicLocalLaws
