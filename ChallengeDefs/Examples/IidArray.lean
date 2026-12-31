import Mathlib
import ChallengeDefs.Truncation.Transfer

/-! Definitions copied from `AnisotropicLocalLaws.Examples.IidArray` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Finset ProbabilityTheory

open scoped BigOperators ENNReal

namespace AnisotropicLocalLaws

section Iid

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n p : ℕ} {ρ : Measure ℝ}

/-- The entries are measurable and independent, with common law `ρ`. -/
structure IidArray (P : Measure Ω) (Y : Ω → Matrix (Fin n) (Fin p) ℝ) (ρ : Measure ℝ) : Prop where
  meas : ∀ a b, Measurable fun ω => Y ω a b
  indep : iIndepFun (fun (q : Fin n × Fin p) ω => Y ω q.1 q.2) P
  law : ∀ a b, P.map (fun ω => Y ω a b) = ρ

variable {Y : Ω → Matrix (Fin n) (Fin p) ℝ}

end Iid

/-- The sample space of an `n × p(n)` array of real numbers. -/
abbrev ArrΩ (p : ℕ → ℕ) (n : ℕ) : Type := Fin n × Fin (p n) → ℝ

/-- The matrix of the coordinates. -/
def arrY (p : ℕ → ℕ) (n : ℕ) (ω : ArrΩ p n) : Matrix (Fin n) (Fin (p n)) ℝ :=
  Matrix.of fun a b => ω (a, b)

end AnisotropicLocalLaws
