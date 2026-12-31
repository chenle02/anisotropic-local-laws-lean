import Mathlib
import ChallengeDefs.Examples.IidArray

/-! Definitions copied from `AnisotropicLocalLaws.Examples.HeavyEntry` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Finset ProbabilityTheory

open scoped BigOperators Topology

namespace AnisotropicLocalLaws

/-- A probability law symmetric about zero, with second moment one,
exponent `ν > 4`, and two-sided tail bounds `c s^(-ν) ≤ P(|x| > s) ≤ C s^(-ν)`
for `s ≥ 1`, with `c > 0`. -/
structure HeavyLaw (ρ : Measure ℝ) (ν c C : ℝ) : Prop where
  prob : IsProbabilityMeasure ρ
  symm : ρ.map (fun x => -x) = ρ
  var : ∫ x, x ^ 2 ∂ρ = 1
  nu : 4 < ν
  c_pos : 0 < c
  lower : ∀ s : ℝ, 1 ≤ s → c * s ^ (-ν) ≤ ρ.real {x | s < |x|}
  upper : ∀ s : ℝ, 1 ≤ s → ρ.real {x | s < |x|} ≤ C * s ^ (-ν)

/-- The cutoff `n^(2/ν + δ)`. -/
noncomputable def exK (ν δ : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ (2 / ν + δ)

/-- The truncated second moment `E[y² 1(|y| ≤ K)]`. -/
noncomputable def exS2 (ρ : Measure ℝ) (K : ℝ) : ℝ := ∫ x, cutE K x ^ 2 ∂ρ

/-- The normalized truncated entry `n^(-1/2) s_n⁻¹ x 1(|x| ≤ K)`,
where `K = n^(2/ν + δ)` and `s_n²` is the truncated second moment. -/
noncomputable def exG (ρ : Measure ℝ) (ν δ : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (√(n : ℝ))⁻¹ * ((√(exS2 ρ (exK ν δ n)))⁻¹ * cutE (exK ν δ n) x)

/-- The fourth-moment constant `4 E y⁴`. -/
noncomputable def exC4 (ρ : Measure ℝ) : ℝ := 4 * ∫ x, x ^ 4 ∂ρ

end AnisotropicLocalLaws
