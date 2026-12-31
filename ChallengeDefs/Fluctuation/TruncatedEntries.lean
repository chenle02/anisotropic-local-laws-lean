import Mathlib
import ChallengeDefs.Fluctuation.MomentRecursion
import ChallengeDefs.Fluctuation.SiteGamma

/-! Definitions copied from `AnisotropicLocalLaws.Fluctuation.TruncatedEntries` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Finset ProbabilityTheory

open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section Rand

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- Measurable independent centered entries with second moment `1/n`,
fourth moment at most `C4/n²`, and pointwise support bound `χ`,
where `n^(-1/2) ≤ χ ≤ 1` and `cχ > 0`. -/
structure Entries (μ : ∀ n, Measure (Ω n)) (p : ℕ → ℕ)
    (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ) (χ : ℕ → ℝ) (C4 cχ : ℝ) : Prop where
  C4_nonneg : 0 ≤ C4
  meas : ∀ n a b, Measurable fun ω => Z n ω a b
  law : ∀ n a b, EntryLaw (μ n) (fun ω => Z n ω a b) n (χ n) C4
  indep : ∀ n, iIndepFun (fun (q : Sx p n) ω => Z n ω q.1 q.2) (μ n)
  low : ∀ n : ℕ, (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ χ n
  le_one : ∀ n, χ n ≤ 1
  c_pos : 0 < cχ

variable {μ : ∀ n, Measure (Ω n)} {p : ℕ → ℕ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χ : ℕ → ℝ} {C4 cχ : ℝ}

/-- `κ_{k+1}` of the entries. -/
noncomputable def kpZ (μ : ∀ n, Measure (Ω n)) (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ)
    (k n : ℕ) (s : Sx p n) : ℝ := CumulantRecursion.cumulant (k + 1) (fun ω => Z n ω s.1 s.2) (μ n)

variable [∀ n, IsProbabilityMeasure (μ n)]

end Rand

end AnisotropicLocalLaws
