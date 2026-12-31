import Mathlib
import ChallengeDefs.Fluctuation.TruncatedEntries
import ChallengeDefs.Probability.UniformSelection

/-! Definitions copied from `AnisotropicLocalLaws.LocalLaw.Assumptions` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter ProbabilityTheory

open scoped Matrix Matrix.Norms.L2Operator BigOperators ENNReal

universe u w

namespace AnisotropicLocalLaws

/-- The standing assumptions at one size, including independent identically distributed
centered entries of variance 1/n, fourth moments, bounded matrix norms and aspect ratio,
and stochastic control of the largest entry by χ with threshold function r. -/
structure ModelAt {n : ℕ} (M : RowModel.{u} n) (τ₀ C4 cχ : ℝ) (r : ℝ → ℝ → ℕ) : Prop where
  symm_B : M.Bᵀ = M.B
  symm_A : M.Aᵀ = M.A
  meas : ∀ a b, Measurable fun ω => M.Z ω a b
  int4 : ∀ a b, Integrable (fun ω => M.Z ω a b ^ 4) M.μ
  mean : ∀ a b, ∫ ω, M.Z ω a b ∂M.μ = 0
  var : ∀ a b, ∫ ω, M.Z ω a b ^ 2 ∂M.μ = (n : ℝ)⁻¹
  fourth : ∀ a b, ∫ ω, M.Z ω a b ^ 4 ∂M.μ ≤ C4 / (n : ℝ) ^ 2
  indep : iIndepFun (fun (q : Fin n × Fin M.p) ω => M.Z ω q.1 q.2) M.μ
  ident : ∀ q q' : Fin n × Fin M.p,
    IdentDistrib (fun ω => M.Z ω q.1 q.2) (fun ω => M.Z ω q'.1 q'.2) M.μ M.μ
  norm_A_low : 1 ≤ n → τ₀ ≤ ‖cx M.A‖
  norm_A : ‖cx M.A‖ ≤ τ₀⁻¹
  norm_B : ‖cx M.B‖ ≤ τ₀⁻¹
  aspect_low : τ₀ * n ≤ M.p
  aspect : (M.p : ℝ) ≤ τ₀⁻¹ * n
  chi_low : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ M.χ
  chi_high : M.χ ≤ (n : ℝ) ^ (-cχ)
  supp : SDomAt M.μ (U := Unit) (fun _ ω => ⨆ q : Fin n × Fin M.p, |M.Z ω q.1 q.2|)
    (fun _ _ => M.χ) r n

end AnisotropicLocalLaws
