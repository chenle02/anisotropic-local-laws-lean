import Mathlib
import ChallengeDefs.Comparison.MatchedLaw
import ChallengeDefs.Eigenvalues.Atoms
import ChallengeDefs.Ridge.Continuation
import ChallengeDefs.SampleNorm.Interpolation

/-! Definitions copied from `AnisotropicLocalLaws.Ridge.EventualConditions` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Set

open scoped Matrix Matrix.Norms.L2Operator BigOperators MatrixOrder

universe u

namespace AnisotropicLocalLaws

/-- A ridge model at size n, with its probability space, dimensions, matrices and entry bound. -/
structure RidgeRow (n : ℕ) : Type (u + 1) where
  /-- The probability space. -/
  Ω : Type u
  [mΩ : MeasurableSpace Ω]
  /-- The probability measure. -/
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  /-- The number of columns. -/
  p : ℕ
  /-- The matrix `Σ`. -/
  Sg : Matrix (Fin p) (Fin p) ℝ
  /-- The matrix `V`. -/
  V : Matrix (Fin p) (Fin p) ℝ
  /-- The matrix between `Zᵀ` and `Z`. -/
  A : Matrix (Fin n) (Fin n) ℝ
  /-- The random matrix. -/
  Z : Ω → Matrix (Fin n) (Fin p) ℝ
  /-- The bound on the support of the entries in the standing assumptions. -/
  χ : ℝ

attribute [instance] RidgeRow.mΩ RidgeRow.prob

/-- The model with the additive matrix `B_V = Σ^{-1/2} V Σ^{-1/2}`. -/
noncomputable abbrev RidgeRow.toRow {n : ℕ} (M : RidgeRow.{u} n) : RowModel.{u} n :=
  RowModel.mk (n := n) M.Ω M.μ M.p (ridgeB (CFC.sqrt M.Sg) M.V) M.A M.Z M.χ

variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {p : ℕ → ℕ} {Sg V : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χ : ℕ → ℝ} {τ₀ C4 cχ τ : ℝ}

end AnisotropicLocalLaws
