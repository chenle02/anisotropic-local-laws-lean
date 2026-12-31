import Mathlib
import ChallengeDefs.BoundedSupport.EdgeLaw
import ChallengeDefs.LocalLaw.ExteriorAnisotropic
import ChallengeDefs.Stability.Grid

/-! Definitions copied from `AnisotropicLocalLaws.Stability.EdgeCase` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Set Topology

open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

/-- The lower constant of `|Q| ≥ c √(κ + Im w)`. -/
noncomputable def stabCS (τ₀ τ : ℝ) : ℝ := √(1 / (2 * edgeKc τ₀ τ))

/-- A constant Γ for the quadratic estimate of the edge coordinates. -/
noncomputable def stabGam (τ₀ τ : ℝ) : ℝ := max (max (edgeGam τ₀ τ) (1 / 4)) (6 / edgeCD τ₀ τ)

/-- A comparison constant in `|v - m| ≤ c|P - Q| + δ`. -/
noncomputable def stabC8 (τ₀ τ : ℝ) : ℝ := max (8 * τ₀⁻¹ / τ ^ 2) 1

/-- A comparison constant in `|P - Q| ≤ c|v - m|`. -/
noncomputable def stabC3 (τ₀ τ : ℝ) : ℝ := max (3 / (τ₀ ^ 2 * edgeTh τ₀ τ ^ 2)) 1

/-- A perturbation radius around m for the edge estimates. -/
noncomputable def stabLam (τ₀ τ : ℝ) : ℝ := min (edgeLam τ₀ τ) 1

/-- The lower bound of `|Q(w_{j₁})|`. -/
noncomputable def stabCQ (τ₀ τ : ℝ) : ℝ := min (stabCS τ₀ τ * √(edgeTau τ₀ τ / 32)) 1

/-- The upper bound `√(1 + τ⁻¹)` of `g = √(κ + η)` on the domain. -/
noncomputable def stabBg (τ : ℝ) : ℝ := √(1 + τ⁻¹)

/-- The edge stability constant, depending only on τ₀ and τ. -/
noncomputable def edgeC0 (τ₀ τ : ℝ) : ℝ :=
  max 1 ((stabC8 τ₀ τ * stabGam τ₀ τ * ((stabCS τ₀ τ)⁻¹ + 1) +
      stabC8 τ₀ τ * (2 + √5) * √(stabGam τ₀ τ) * (2 * (stabCS τ₀ τ)⁻¹ * √(stabGam τ₀ τ) + 1) +
      2 * (stabBg τ + 1)) + 2 / edgeCD τ₀ τ * (stabBg τ + 1))

/-- A threshold for the logarithmic residual bound in the edge estimates. -/
noncomputable def stabEps (τ₀ τ : ℝ) : ℝ :=
  min (min (descEps τ₀ (2 * τ⁻¹) (edgeCM τ₀ τ)⁻¹ (edgeCD τ₀ τ)) 1)
    (min (min (edgeCD τ₀ τ * stabLam τ₀ τ / 4) (τ₀ / (4 * edgeL τ₀ τ)))
      (min (edgeCD τ₀ τ * stabCQ τ₀ τ / (16 * stabC3 τ₀ τ))
        (stabCQ τ₀ τ ^ 2 / (4 * stabGam τ₀ τ))))

/-- A threshold for the grid increment `2τ₀⁻¹N⁻³` in the edge estimates. -/
noncomputable def stabEll (τ₀ τ : ℝ) : ℝ :=
  min (descLam τ₀ (edgeCM τ₀ τ)⁻¹ (edgeCD τ₀ τ)) (stabLam τ₀ τ) / 2

/-- Bounds on size, mesh, logarithmic error and coordinate increments for edge stability. -/
structure EdgeSizeOK (τ₀ τ : ℝ) (N : ℕ) : Prop where
  one_le : 1 ≤ N
  top : 1 + mesh N ≤ τ⁻¹
  log : (Real.log N)⁻¹ ≤ stabEps τ₀ τ
  gap : 2 * τ₀⁻¹ * (N : ℝ) ^ (-3 : ℝ) ≤ stabEll τ₀ τ
  mesh_le : mesh N ≤ edgeTau τ₀ τ / 32
  move : 2 * (edgeLawEps τ₀ τ τ₀⁻¹ N + edgeLawEps τ₀ τ τ₀⁻¹ N) ≤
    min (stabCS τ₀ τ) 1 * √((N : ℝ) ^ (-1 : ℝ))
  small : stabC8 τ₀ τ * ((2 + √5) * √(stabGam τ₀ τ * (Real.log N)⁻¹)) + (Real.log N)⁻¹ ≤
    stabLam τ₀ τ / 2

end AnisotropicLocalLaws
