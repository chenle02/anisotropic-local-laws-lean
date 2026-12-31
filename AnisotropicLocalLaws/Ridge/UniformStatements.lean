import AnisotropicLocalLaws.LocalLaw.UniformCore
import AnisotropicLocalLaws.Ridge.EventualConditions

/-! # Ridge errors and finite-size probability bounds

`RidgeUniformError` defines the error between the ridge inverse and its deterministic equivalent.
`RidgeUniformBounds` specifies the inverse norm bound and three stochastic error bounds
at a fixed size.
-/

open MeasureTheory Filter Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators MatrixOrder

universe u

namespace AnisotropicLocalLaws

/-- The regularized inverse minus its deterministic equivalent. -/
noncomputable def RidgeUniformError {n : ℕ} (M : RidgeRow.{u} n) (ω : M.Ω) :
    Matrix (Fin M.p) (Fin M.p) ℝ :=
  ridgeQ (CFC.sqrt M.Sg) M.V M.A (M.Z ω) -
    ridgeQbar M.Sg M.V (ridgeQ0 M.toRow.B M.A)

/-- Inverse norm, anisotropic and two trace probability bounds at one size.
Deterministic vectors and weights are quantified outside their tail events. -/
def RidgeUniformBounds {n : ℕ} (M : RidgeRow.{u} n) (τ₀ τ ε D : ℝ) : Prop :=
  M.μ.real {ω | IsUnit (CFC.sqrt M.Sg * (M.Z ω)ᵀ * M.A * M.Z ω * CFC.sqrt M.Sg + M.V) ∧
    ‖cx (ridgeQ (CFC.sqrt M.Sg) M.V M.A (M.Z ω))‖ ≤ (τ₀ * τ)⁻¹}ᶜ ≤ (n : ℝ) ^ (-D) ∧
  (∀ x y : Fin M.p → ℝ,
    M.μ.real {ω | (n : ℝ) ^ ε * ((M.χ + (n : ℝ) ^ (-(1 / 2 : ℝ))) *
        (√(∑ a, x a ^ 2) * √(∑ a, y a ^ 2))) <
      ‖(fun a => (x a : ℂ)) ⬝ᵥ (cx (RidgeUniformError M ω)).mulVec
        (fun a => (y a : ℂ))‖} ≤ (n : ℝ) ^ (-D)) ∧
  (∀ W : Matrix (Fin M.p) (Fin M.p) ℝ, ‖cx W‖ ≤ 1 →
    M.μ.real {ω | (n : ℝ) ^ ε * (M.χ + (n : ℝ) ^ (-(1 / 2 : ℝ))) <
      |(M.p : ℝ)⁻¹ * Matrix.trace (RidgeUniformError M ω * W)|} ≤ (n : ℝ) ^ (-D)) ∧
  M.μ.real {ω | (n : ℝ) ^ ε * (n : ℝ)⁻¹ <
    |(M.p : ℝ)⁻¹ * Matrix.trace (RidgeUniformError M ω * M.Sg)|} ≤ (n : ℝ) ^ (-D)

end AnisotropicLocalLaws
