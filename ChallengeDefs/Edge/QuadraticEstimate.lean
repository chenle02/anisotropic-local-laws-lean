import Mathlib
import ChallengeDefs.Edge.NearEdge

/-! Definitions copied from `AnisotropicLocalLaws.Edge.QuadraticEstimate` by `scripts/comparator/generate.py`. -/

open Metric Set

open scoped Matrix Matrix.Norms.L2Operator BigOperators Topology ComplexConjugate

namespace AnisotropicLocalLaws

/-- `ϑ = (2/τ + 2L)⁻¹`, so that `‖M‖ + ‖R‖ ≤ ϑ⁻¹` near the edge. -/
noncomputable def edgeTh (τ₀ τ : ℝ) : ℝ := (2 / τ + 2 * edgeL τ₀ τ)⁻¹

/-- `λ₂ = τ₀²ϑ³r_*/8`. -/
noncomputable def edgeLam (τ₀ τ : ℝ) : ℝ := τ₀ ^ 2 * edgeTh τ₀ τ ^ 3 * edgeRc τ₀ τ / 8

/-- `Γ = 16L²τ₀⁻²τ⁻¹`. -/
noncomputable def edgeGam (τ₀ τ : ℝ) : ℝ := 16 * edgeL τ₀ τ ^ 2 * τ₀⁻¹ ^ 2 * τ⁻¹

/-- A coordinate centered at the edge parameter that makes the edge map quadratic,
respects conjugation, and differs from translation by a map with Lipschitz constant `1/2`. -/
structure IsEdgeChart {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
    (B : Matrix p p ℝ) (A : Matrix n n ℝ) (τ₀ τ e he : ℝ) (ψ : ℂ → ℂ) : Prop where
  zero : ψ he = 0
  sq : ∀ h ∈ ball (he : ℂ) (edgeRc τ₀ τ),
    zt B A h = e + (deriv (deriv (xtilde B A)) he : ℝ) / 2 * ψ h ^ 2
  symm : ∀ h ∈ ball (he : ℂ) (edgeRc τ₀ τ), ψ (conj h) = conj (ψ h)
  lip : ∀ h ∈ ball (he : ℂ) (edgeRc τ₀ τ), ∀ h' ∈ ball (he : ℂ) (edgeRc τ₀ τ),
    ‖ψ h - ψ h' - (h - h')‖ ≤ 1 / 2 * ‖h - h'‖

end AnisotropicLocalLaws
