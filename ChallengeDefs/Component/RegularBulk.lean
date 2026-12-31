import Mathlib
import ChallengeDefs.Dyson.ExistsUnique

/-! Definitions copied from `AnisotropicLocalLaws.Component.RegularBulk` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Set

open scoped Topology Matrix Matrix.Norms.L2Operator

namespace AnisotropicLocalLaws

variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]

/-- `I_{k,τ'} = [l_k + τ', u_k - τ']` for the component `(l, u) = (l_k, u_k)`. -/
def Ibulk (l u τ' : ℝ) : Set ℝ := Icc (l + τ') (u - τ')

/-- Bulk regularity: the interval has length at least τ, and on every trimmed interval
h has boundary values whose imaginary parts are bounded below by a positive constant c τ'. -/
structure RegBulk (B : Matrix p p ℝ) (A : Matrix n n ℝ) (l u τ : ℝ) (c : ℝ → ℝ) : Prop where
  length : τ ≤ u - l
  pos : ∀ τ', 0 < τ' → 0 < c τ'
  boundary : ∀ τ', 0 < τ' → ∀ E ∈ Ibulk l u τ', ∃ h₀ : ℂ,
    Tendsto (fun η : ℝ => (⟨E, η⟩ : ℂ) - phi A (mdet B A ⟨E, η⟩)) (𝓝[>] 0) (𝓝 h₀) ∧ c τ' ≤ h₀.im

/-- The domain `Θ̃^bulk_k(τ, τ')`. -/
def ThetaBulk (l u τ τ' : ℝ) : Set ℂ :=
  {z | |z.re| ≤ τ⁻¹ ∧ z.re ∈ Ibulk l u τ' ∧ 0 < z.im ∧ z.im ≤ τ⁻¹}

/-- The lower bound `ω = ½ min{c(τ'/2), τ'}` for Im h in the bulk. -/
noncomputable def omegaB (c : ℝ → ℝ) (τ' : ℝ) : ℝ := 1 / 2 * min (c (τ' / 2)) τ'

end AnisotropicLocalLaws
