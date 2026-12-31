import Mathlib
import ChallengeDefs.Dyson.LimitingMeasure

/-! Definitions copied from `AnisotropicLocalLaws.Dyson.SupportData` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Set Topology

open scoped Matrix Matrix.Norms.L2Operator BigOperators

open AnisotropicLocalLaws.StieltjesTransform (stieltjes)

open AnisotropicLocalLaws.EmpiricalMeasure (empiricalMeasure)

namespace AnisotropicLocalLaws

/-- A support decomposition into a finite atom set and disjoint nondegenerate intervals,
with denominator and spectral avoidance conditions outside the support. -/
structure SuppData (F : Measure ℝ) (y n : ℝ) {N : ℕ} (a : Fin N → ℝ) (specB : Set ℝ)
    (atoms : Finset ℝ) {ι : Type*} (l u : ι → ℝ) : Prop where
  /-- `supp F` is the union of the atoms and the interval components. -/
  supp_eq : F.support = (atoms : Set ℝ) ∪ ⋃ k, Icc (l k) (u k)
  /-- The interval components are nondegenerate. -/
  lt : ∀ k, l k < u k
  /-- The interval components are pairwise disjoint. -/
  comp_disj : Pairwise fun j k => Disjoint (Icc (l j) (u j)) (Icc (l k) (u k))
  /-- Every atom has positive mass. -/
  atom_pos : ∀ g ∈ atoms, 0 < F.real {g}
  /-- An interval component contains no atom. -/
  comp_atom : ∀ k, ∀ g ∈ atoms, g < l k ∨ u k < g
  /-- Off the support, `1 + a m(x)` is nonzero for each listed eigenvalue a. -/
  gapA : ∀ x, OffSupp atoms l u x → ∀ i, 1 + a i * (y * stj F x) ≠ 0
  /-- Off the support, the transformed parameter h(x) avoids the spectrum of B. -/
  gapB : ∀ x, OffSupp atoms l u x → x - phiA a n (y * stj F x) ∉ specB

section Model

variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ}

/-- The eigenvalues of real symmetric A in decreasing order, indexed by its dimension. -/
noncomputable def eigList (hA : Aᵀ = A) : Fin (Fintype.card n) → ℝ :=
  (show (cx A).IsHermitian from real_symmetric_matrix_hermitian A hA).eigenvalues₀

/-- Support data for the deterministic law, its aspect ratio, the eigenvalues of A,
and the spectrum of B. -/
abbrev ModelSupp (hA : Aᵀ = A) (B : Matrix p p ℝ) (atoms : Finset ℝ) {ι : Type*}
    (l u : ι → ℝ) : Prop :=
  SuppData (detLaw B A) ((Fintype.card p : ℝ) / Fintype.card n) (Fintype.card n) (eigList hA)
    (spectrum ℝ B) atoms l u

end Model

end AnisotropicLocalLaws
