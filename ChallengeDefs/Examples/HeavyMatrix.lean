import Mathlib
import ChallengeDefs.Examples.HeavyEntry

/-! Definitions copied from `AnisotropicLocalLaws.Examples.HeavyMatrix` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Finset ProbabilityTheory

open scoped BigOperators Topology

namespace AnisotropicLocalLaws

/-- The normalized truncated entry with cutoff `max(n, n₀)^(2/ν + δ)`
and normalization from the corresponding truncated second moment. -/
noncomputable def exGm (ρ : Measure ℝ) (ν δ : ℝ) (n₀ n : ℕ) (x : ℝ) : ℝ :=
  (√(n : ℝ))⁻¹ * ((√(exS2 ρ (exK ν δ (max n n₀))))⁻¹ * cutE (exK ν δ (max n n₀)) x)

section Model

variable {Ω : ℕ → Type*} {p : ℕ → ℕ}

/-- The matrix obtained by applying `exG` to each array entry. -/
noncomputable def exZ (ρ : Measure ℝ) (ν δ : ℝ) (Y : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ)
    (n : ℕ) (ω : Ω n) : Matrix (Fin n) (Fin (p n)) ℝ :=
  (Y n ω).map (exG ρ ν δ n)

/-- The same matrix with the cutoff of index `max(n, n₀)`. -/
noncomputable def exZm (ρ : Measure ℝ) (ν δ : ℝ) (n₀ : ℕ)
    (Y : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ) (n : ℕ) (ω : Ω n) :
    Matrix (Fin n) (Fin (p n)) ℝ :=
  (Y n ω).map (exGm ρ ν δ n₀ n)

variable [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {Y : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ} {ρ : Measure ℝ} {ν c C δ : ℝ}

end Model

end AnisotropicLocalLaws
