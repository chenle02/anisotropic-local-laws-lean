import Mathlib
import ChallengeDefs.LocalLaw.UniformCore
import ChallengeDefs.LocalLaw.UniformOutsideSpectrum

/-! Definitions copied from `AnisotropicLocalLaws.LocalLaw.EntrywiseCore` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Finset

open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

/-- The resolvent error matrix J - Π at one size. -/
noncomputable def entryError {n : ℕ} (M : RowModel.{u} n) (z : ℂ) (ω : M.Ω) :
    Matrix (Idx (Fin M.p) (Fin n)) (Idx (Fin M.p) (Fin n)) ℂ :=
  Jmat M.B M.A z (M.Z ω) - Pimat M.B M.A z (mdet M.B M.A z)

/-- Probability bounds for individual entries and their maximum, and for the maximum
of matrix coefficients in each deterministic real orthonormal basis. -/
def MatrixEntryTails {Ω I : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [Fintype I]
    (K : Ω → Matrix I I ℂ) (n : ℕ) (ε D ζ : ℝ) : Prop :=
  (∀ a b, μ.real {ω | (n : ℝ) ^ ε * ζ < ‖K ω a b‖} ≤ (n : ℝ) ^ (-D)) ∧
  μ.real {ω | (n : ℝ) ^ ε * ζ < ⨆ q : I × I, ‖K ω q.1 q.2‖} ≤ (n : ℝ) ^ (-D) ∧
  ∀ b : OrthonormalBasis I ℝ (EuclideanSpace ℝ I),
    μ.real {ω | (n : ℝ) ^ ε * ζ < ⨆ q : I × I,
      ‖(fun a => ((b q.1 a : ℝ) : ℂ)) ⬝ᵥ
        (K ω).mulVec (fun a => ((b q.2 a : ℝ) : ℂ))‖} ≤ (n : ℝ) ^ (-D)

/-- Entrywise probability bounds for J - Π at cutoff `n^ε ζ`. -/
def EntrywiseBound {n : ℕ} (M : RowModel.{u} n) (ε D : ℝ) (z : ℂ) (ζ : ℝ) : Prop :=
  MatrixEntryTails M.μ (entryError M z) n ε D ζ

end AnisotropicLocalLaws
