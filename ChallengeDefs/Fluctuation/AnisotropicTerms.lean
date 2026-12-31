import Mathlib
import ChallengeDefs.Stability.Segments
import ChallengeDefs.Truncation.Transfer

/-! Definitions copied from `AnisotropicLocalLaws.Fluctuation.AnisotropicTerms` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Finset ProbabilityTheory

open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

section Defs

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
  {U : ℕ → Type*} {p : ℕ → ℕ} (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
  (A : ∀ n, Matrix (Fin n) (Fin n) ℝ) (z : ∀ n, U n → ℂ)
  (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ)

/-- The expectation of `(Γ[J] J)_{xy}` times
`(Υ°_{xy})^(e - 1) conj(Υ°_{xy})^e` at the selected spectral and vector labels. -/
noncomputable def anFirst (e n : ℕ) (v : Ux U p n) : ℂ :=
  ∫ ω, GU B A z Z n v ω * Wpow e (Uv B A z Z n v ω) ∂(μ n)

/-- The sum over sites of the expected derivative of order `k` of
`w (Υ°)^(e - 1) conj(Υ°)^e`, weighted by the entry cumulant of order `k + 1` over `k!`. -/
noncomputable def anX (e k n : ℕ) (v : Ux U p n) : ℂ :=
  ∑ s : Sx p n, ((kpZ μ Z k n s / k.factorial : ℝ) : ℂ) *
    ∫ ω, iteratedDeriv k (fun t => aU B A z Z n v s ω t * Wpow e (yU B A z Z n v s ω t))
      (Z n ω s.1 s.2) ∂(μ n)

/-- The expected entry times `w (Υ°)^(e - 1) conj(Υ°)^e` minus
the cumulant terms of orders one through `l` at the specified site. -/
noncomputable def anR (e l n : ℕ) (v : Ux U p n) (s : Sx p n) : ℂ :=
  (∫ ω, (Z n ω s.1 s.2 : ℂ) *
      (aU B A z Z n v s ω (Z n ω s.1 s.2) * Wpow e (Uv B A z Z n v ω)) ∂(μ n)) -
    ∑ k ∈ Icc 1 l, ((kpZ μ Z k n s / k.factorial : ℝ) : ℂ) *
      ∫ ω, iteratedDeriv k (fun t => aU B A z Z n v s ω t * Wpow e (yU B A z Z n v s ω t))
        (Z n ω s.1 s.2) ∂(μ n)

end Defs

/-- An expansion order that depends only on the decay exponent `D`, the support exponent `c` and
the moment index `e`. The number `12 + 26 (2e - 1)` is the growth exponent of the moment product. -/
noncomputable def cumulantOrder (D c : ℝ) (e : ℕ) : ℕ :=
  ⌊4 * (((12 + 26 * (2 * e - 1) : ℕ) : ℝ) + D + 4) / c + 1⌋₊ + 1

end AnisotropicLocalLaws
