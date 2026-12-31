import Mathlib
import ChallengeDefs.Resolvent.ModelBounds

/-! Definitions copied from `AnisotropicLocalLaws.Probability.UniformSelection` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter

open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u v w

namespace AnisotropicLocalLaws

section OneSize

variable {Ω : Type u} [MeasurableSpace Ω]

/-- `ξ ≺ ζ` at one size: the bound holds for each `ε`, `D` whose threshold `r ε D` is at most
`n`. -/
def SDomAt (μ : Measure Ω) {U : Type w} (ξ ζ : U → Ω → ℝ) (r : ℝ → ℝ → ℕ) (n : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ D : ℝ, 0 < D → r ε D ≤ n → ∀ u : U,
    μ.real {ω | (n : ℝ) ^ ε * ζ u ω < ξ u ω} ≤ (n : ℝ) ^ (-D)

variable {μ : Measure Ω} {U : Type w}

end OneSize

/-- A model with `n` rows: a probability space, a column count, deterministic
matrices, a random `n` by `p` matrix, and a support parameter. -/
structure RowModel (n : ℕ) : Type (u + 1) where
  /-- The probability space. -/
  Ω : Type u
  [mΩ : MeasurableSpace Ω]
  /-- The probability measure. -/
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  /-- The number of columns. -/
  p : ℕ
  /-- The additive matrix. -/
  B : Matrix (Fin p) (Fin p) ℝ
  /-- The matrix between `Zᵀ` and `Z`. -/
  A : Matrix (Fin n) (Fin n) ℝ
  /-- The random matrix. -/
  Z : Ω → Matrix (Fin n) (Fin p) ℝ
  /-- The entry support parameter. -/
  χ : ℝ

attribute [instance] RowModel.mΩ RowModel.prob

/-- **High probability, uniformly over the class `Adm`**: one threshold for each `D`. -/
def UWHP (Adm : ∀ n, RowModel.{u} n → Prop) (Ξ : ∀ n (M : RowModel.{u} n), Set M.Ω) : Prop :=
  ∀ D : ℝ, 0 < D → ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, Adm n M →
    M.μ.real (Ξ n M)ᶜ ≤ (n : ℝ) ^ (-D)

/-- **`ξ ≺ ζ`, uniformly over the class `Adm` and the labels.** The label set may depend on the
model (a spectral domain does). -/
def USDom (Adm : ∀ n, RowModel.{u} n → Prop) {U : ∀ n, RowModel.{u} n → Type w}
    (ξ ζ : ∀ n (M : RowModel.{u} n), U n M → M.Ω → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ D : ℝ, 0 < D → ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, Adm n M →
    ∀ u : U n M, M.μ.real {ω | (n : ℝ) ^ ε * ζ n M u ω < ξ n M u ω} ≤ (n : ℝ) ^ (-D)

variable {Adm : ∀ n, RowModel.{u} n → Prop}

end AnisotropicLocalLaws
