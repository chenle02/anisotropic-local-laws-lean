import Mathlib
import ChallengeDefs.Component.LineAboveGap

/-! Definitions copied from `AnisotropicLocalLaws.Component.ExteriorBounds` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Set Topology

open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

/-- `Θ̃^out(τ, τ')`: `|E| ≤ τ⁻¹`, `dist(E, supp F) ≥ τ'`, `0 < η ≤ τ⁻¹`. -/
def ThetaOut (F : Measure ℝ) (τ τ' : ℝ) : Set ℂ :=
  {z | |z.re| ≤ τ⁻¹ ∧ τ' ≤ Metric.infDist z.re F.support ∧ 0 < z.im ∧ z.im ≤ τ⁻¹}

/-- `L' = 2(τ₀⁻¹ + C₁ + 1)²/τ'²`, with `C₁ = imhH τ τ₀ = 8τ₀⁻²(1 + 2τ⁻¹)`, the bound of `|h|` on
`|z| ≤ 2τ⁻¹`. -/
noncomputable def Lext (τ τ₀ τ' : ℝ) : ℝ := 2 * (τ₀⁻¹ + imhH τ τ₀ + 1) ^ 2 / τ' ^ 2

/-- The exterior scale `min{τ₀²τ'²/(2L'), τ'/(2 + 4τ₀⁻³L'²τ'⁻²)}`, where `L' = Lext τ τ₀ τ'`. -/
noncomputable def nuExt (τ τ₀ τ' : ℝ) : ℝ :=
  min (τ₀ ^ 2 * τ' ^ 2 / (2 * Lext τ τ₀ τ'))
    (τ' / (2 + 4 * (τ₀ ^ 3)⁻¹ * Lext τ τ₀ τ' ^ 2 * (τ' ^ 2)⁻¹))

/-- The norm bound `imhUp (nuExt τ τ₀ τ') τ τ₀` for M and R on the exterior domain. -/
noncomputable def Kext (τ τ₀ τ' : ℝ) : ℝ := imhUp (nuExt τ τ₀ τ') τ τ₀

end AnisotropicLocalLaws
