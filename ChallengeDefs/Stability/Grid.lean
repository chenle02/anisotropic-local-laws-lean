import Mathlib
import ChallengeDefs.Stability.Definition

/-! Definitions copied from `AnisotropicLocalLaws.Stability.Grid` by `scripts/comparator/generate.py`. -/

open Filter Set Topology

open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

/-- At size N, heights lie between N⁻¹ and τ⁻¹, real parts have modulus at most τ⁻¹,
and every point directly above a domain point up to height τ⁻¹ also belongs to the domain. -/
structure SegDomAt (τ : ℝ) (S : ℕ → Set ℂ) (N : ℕ) : Prop where
  im_inv : ∀ z ∈ S N, (N : ℝ)⁻¹ ≤ z.im
  high : ∀ z ∈ S N, z.im ≤ τ⁻¹
  re_le : ∀ z ∈ S N, |z.re| ≤ τ⁻¹
  vert : ∀ z ∈ S N, ∀ η' : ℝ, z.im ≤ η' → η' ≤ τ⁻¹ → (⟨z.re, η'⟩ : ℂ) ∈ S N

/-- The bound `max(4/ϑ, τ₀⁻¹)` for resolvents, the matrix norm and the aspect ratio. -/
noncomputable def descL (τ₀ ϑ : ℝ) : ℝ := max (4 / ϑ) τ₀⁻¹

/-- A perturbation radius chosen to preserve the determinant lower bound. -/
noncomputable def descLam (τ₀ ϑ cD : ℝ) : ℝ :=
  min (τ₀ ^ 2 * ϑ ^ 3 / 4) (cD / (4 * descL τ₀ ϑ ^ 12))

/-- A lower bound for α at the top of the grid when `|w| ≤ T`. -/
noncomputable def topA (τ₀ T : ℝ) : ℝ :=
  τ₀ / (τ₀⁻¹ + T + τ₀⁻¹ * (min (1 / 2) (τ₀ / (4 * τ₀⁻¹)))⁻¹) ^ 2

/-- An upper threshold for residual errors in the initial estimate and descent. -/
noncomputable def descEps (τ₀ T ϑ cD : ℝ) : ℝ :=
  min (min (topA τ₀ T / 2) (descLam τ₀ ϑ cD * topA τ₀ T / (2 * τ₀⁻¹)))
    (cD * descLam τ₀ ϑ cD / 4)

end AnisotropicLocalLaws
