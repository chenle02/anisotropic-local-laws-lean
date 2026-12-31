import Mathlib
import ChallengeDefs.Comparison.UniformRegions

/-! Definitions copied from `AnisotropicLocalLaws.Comparison.TestInputs` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Set Finset

open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

/-- A reference ensemble indexed by natural coordinates, together with a spectral
domain and two error functions. -/
structure ComparisonTest where
  Ω : ℕ → Type
  [mΩ : ∀ n, MeasurableSpace (Ω n)]
  μ : ∀ n, Measure (Ω n)
  [prob : ∀ n, IsProbabilityMeasure (μ n)]
  raw : ∀ n, Ω n → ℕ → ℕ → ℝ
  S : Set ℂ
  J : ℂ → ℝ
  K : ℂ → ℝ

attribute [instance] ComparisonTest.mΩ ComparisonTest.prob

/-- The reference finite matrix obtained by restricting the natural coordinate array. -/
def ComparisonTest.matrix (T : ComparisonTest) (n p : ℕ) (ω : T.Ω n) :
    Matrix (Fin n) (Fin p) ℝ := fun a b => T.raw n ω a b

/-- Finite-size support, four-moment matching, and reference resolvent bounds with
threshold functions shared across sizes. -/
structure ComparisonInputAt {n : ℕ} (M : RowModel.{u} n) (T : ComparisonTest) (C4 Cm : ℝ)
    (r₀ : ℝ → ℕ) (rJ rK : ℝ → ℝ → ℕ) : Prop where
  bdd : ∀ᵐ ω ∂M.μ, ∀ a b, |M.Z ω a b| ≤ M.χ
  matched : IidEntries (T.μ n) n M.p (T.matrix n M.p) C4
  matched_bdd : ∀ᵐ ω ∂T.μ n, ∀ a b,
    |T.matrix n M.p ω a b| ≤ Cm * (n : ℝ) ^ (-(1 / 2 : ℝ))
  moments : ∀ a b, ∀ k ∈ Finset.Icc 1 4,
    ∫ ω, T.matrix n M.p ω a b ^ k ∂T.μ n = ∫ ω, M.Z ω a b ^ k ∂M.μ
  J_nonneg : ∀ z ∈ T.S, 0 ≤ T.J z
  K_nonneg : ∀ z ∈ T.S, 0 ≤ T.K z
  small : ∀ ε : ℝ, 0 < ε → r₀ ε ≤ n → ∀ z ∈ T.S, T.J z + T.K z ≤ (n : ℝ) ^ ε
  aniso : SDomAt (T.μ n)
    (U := T.S × (Idx (Fin M.p) (Fin n) → ℝ) × (Idx (Fin M.p) (Fin n) → ℝ))
    (fun w ω => ‖(fun a => (w.2.1 a : ℂ)) ⬝ᵥ
      (Jmat M.B M.A w.1.1 (T.matrix n M.p ω) -
        Pimat M.B M.A w.1.1 (mdet M.B M.A w.1.1)).mulVec (fun a => (w.2.2 a : ℂ))‖)
    (fun w _ => T.J w.1.1 * (√(∑ a, w.2.1 a ^ 2) * √(∑ a, w.2.2 a ^ 2))) rJ n
  averaged : SDomAt (T.μ n) (U := T.S)
    (fun w ω => ‖mn M.B M.A w.1 (T.matrix n M.p ω) - mdet M.B M.A w.1‖)
    (fun w _ => T.K w.1) rK n

/-- The finite-size even-moment comparison bound for the averaged resolvent error. -/
def ComparisonMomentAt {n : ℕ} (M : RowModel.{u} n) (T : ComparisonTest) (ε : ℝ)
    (ℓ : ℕ) (z : ℂ) : Prop :=
  (∫ ω, ‖mn M.B M.A z (M.Z ω) - mdet M.B M.A z‖ ^ (2 * ℓ) ∂M.μ) ≤
    (n : ℝ) ^ ε * ((∫ ω, ‖mn M.B M.A z (T.matrix n M.p ω) - mdet M.B M.A z‖ ^ (2 * ℓ) ∂T.μ n) +
      ((n : ℝ)⁻¹ * (((mdet M.B M.A z).im + T.J z) / z.im) + T.J z ^ 2 + T.K z) ^ (2 * ℓ))

end AnisotropicLocalLaws
