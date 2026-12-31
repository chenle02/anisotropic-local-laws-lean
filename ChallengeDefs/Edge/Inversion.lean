import Mathlib
import ChallengeDefs.Edge.AnalyticCore
import ChallengeDefs.Edge.Derivatives

/-! Definitions copied from `AnisotropicLocalLaws.Edge.Inversion` by `scripts/comparator/generate.py`. -/

open Metric Set

open scoped Matrix Matrix.Norms.L2Operator BigOperators Topology ComplexConjugate

namespace AnisotropicLocalLaws

/-- The Cauchy derivative constant evaluated at the edge bounds and neighborhood radius. -/
noncomputable def edgeKc (τ₀ τ : ℝ) : ℝ := edgeKgen (edgeK0 τ₀ τ) (edgeR1 τ₀ τ)

/-- `r_* = min(r₁/4, τ/(2K))`. -/
noncomputable def edgeRc (τ₀ τ : ℝ) : ℝ := edgeRs (edgeK0 τ₀ τ) (edgeR1 τ₀ τ) τ

/-- `τ_* = τ r_*²/16`. -/
noncomputable def edgeTau (τ₀ τ : ℝ) : ℝ := τ * edgeRc τ₀ τ ^ 2 / 16

/-- Symmetric matrices with bounded norms and aspect ratio, together with a regular edge
and positive regularity parameters at most one. -/
structure EdgeData {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
    (B : Matrix p p ℝ) (A : Matrix n n ℝ) (τ₀ τ e he : ℝ) : Prop where
  symm_B : Bᵀ = B
  symm_A : Aᵀ = A
  tau0_pos : 0 < τ₀
  tau0_le : τ₀ ≤ 1
  tau_pos : 0 < τ
  tau_le : τ ≤ 1
  norm_A : ‖A‖ ≤ τ₀⁻¹
  norm_B : ‖B‖ ≤ τ₀⁻¹
  aspect_low : τ₀ ≤ (Fintype.card p : ℝ) / Fintype.card n
  aspect_up : (Fintype.card p : ℝ) / Fintype.card n ≤ τ₀⁻¹
  regular : IsRegularEdge B A τ e he

end AnisotropicLocalLaws
