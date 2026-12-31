import Mathlib
import ChallengeDefs.BoundedSupport.UniformCore

/-! Definitions copied from `AnisotropicLocalLaws.BoundedSupport.UniformCorollaries` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Set Metric

open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

/-- Two-sided edge control-parameter bounds using the support-dependent scale `edgeX`. -/
def EdgePsiAt {n : ℕ} (M : RowModel.{u} n) (τ₀ τ e : ℝ) (z : ℂ) : Prop :=
  √(edgeClo τ₀ τ) * √(edgeX (detLaw M.B M.A) e z / ((n : ℝ) * z.im)) +
      ((n : ℝ) * z.im)⁻¹ ≤ PsiM M z ∧
    PsiM M z ≤ √(edgeCup τ₀ τ) * √(edgeX (detLaw M.B M.A) e z / ((n : ℝ) * z.im)) +
      ((n : ℝ) * z.im)⁻¹

/-- Two-sided bulk control-parameter bounds with fixed regularity lower bound `c₀`. -/
def BulkPsiAt {n : ℕ} (M : RowModel.{u} n) (τ₀ τ τ' c₀ : ℝ) (z : ℂ) : Prop :=
  bulkPsiLo τ₀ τ τ' c₀ * (√((n : ℝ) * z.im))⁻¹ ≤ PsiM M z ∧
    PsiM M z ≤ bulkPsiUp τ₀ τ' c₀ * (√((n : ℝ) * z.im))⁻¹

/-- Two-sided exterior control-parameter bounds with constants fixed by the parameters. -/
def ExteriorPsiAt {n : ℕ} (M : RowModel.{u} n) (τ₀ τ τ' : ℝ) (z : ℂ) : Prop :=
  extPsiLo τ₀ τ * ((√(n : ℝ))⁻¹ + ((n : ℝ) * z.im)⁻¹) ≤ PsiM M z ∧
    PsiM M z ≤ extPsiUp τ₀ τ' * ((√(n : ℝ))⁻¹ + ((n : ℝ) * z.im)⁻¹)

end AnisotropicLocalLaws
