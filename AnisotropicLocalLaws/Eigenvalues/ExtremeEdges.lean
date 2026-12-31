import AnisotropicLocalLaws.Eigenvalues.CountingBothEdges
import AnisotropicLocalLaws.Eigenvalues.FromCounting
import AnisotropicLocalLaws.Eigenvalues.OutsideLocation

/-! # Averaged edge laws and exponent choices

`EdgeLaw` specifies averaged resolvent control near a sequence of edges at positive heights.
`rig_params` chooses a positive exponent and eventual inequalities that absorb counting
and rigidity constants into an arbitrary positive power of the size.
-/

open MeasureTheory Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator

namespace AnisotropicLocalLaws

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {p : ℕ → ℕ}
  {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ} {A : ∀ n, Matrix (Fin n) (Fin n) ℝ}
  {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ} {e he e' he' : ℕ → ℝ} {τ₀ τ τ' : ℝ}

/-- For every `0 < ε < τ`, the averaged law `|m_n - m| ≺ (nη)⁻¹` holds
on `|Re z - e_n| ≤ τ'` and `n^{-1+ε} ≤ Im z ≤ 1`. -/
def EdgeLaw (μ : ∀ n, Measure (Ω n)) (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ)
    (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ) (A : ∀ n, Matrix (Fin n) (Fin n) ℝ) (e : ℕ → ℝ)
    (τ τ' : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < τ → SDom μ
    (U := fun n => ({z | e n - τ' ≤ z.re ∧ z.re ≤ e n + τ' ∧ (n : ℝ) ^ (-1 + ε) ≤ z.im ∧
      z.im ≤ 1} : Set ℂ))
    (fun n z ω => ‖mn (B n) (A n) z (Z n ω) - mdet (B n) (A n) z‖)
    (fun n z _ => ((n : ℝ) * (z : ℂ).im)⁻¹)

/-- A positive exponent below two thirds satisfies the displayed scale and constant
absorption bounds for all sufficiently large n. -/
theorem rig_params (h0 : 0 < τ₀) (h1 : 0 < τ) (hτ' : 0 < τ') {ε : ℝ} (hε : 0 < ε) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ < 2 / 3 ∧ ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (ε₁ / 2) ≤ cntRate τ₀ τ * (n : ℝ) ^ ε₁ ∧ (n : ℝ) ^ (-(2 / 3) + ε₁) ≤ τ' / 2 ∧
        rigC τ₀ τ * (n : ℝ) ^ (2 * ε₁) ≤ (n : ℝ) ^ ε := by
  have hr := cntRate_pos h0 h1
  refine ⟨min (ε / 4) (1 / 3), by positivity, (min_le_right _ _).trans_lt (by norm_num), ?_⟩
  have h2 : 0 < min (ε / 4) (1 / 3 : ℝ) := by positivity
  have h3 : min (ε / 4) (1 / 3 : ℝ) ≤ ε / 4 := min_le_left _ _
  have h4 : min (ε / 4) (1 / 3 : ℝ) ≤ 1 / 3 := min_le_right _ _
  generalize min (ε / 4) (1 / 3 : ℝ) = ε₁ at *
  filter_upwards [eventually_one_le_natCast, eventually_le_rpow (cntRate τ₀ τ)⁻¹
    (by positivity : 0 < ε₁ / 2), eventually_le_rpow (rigC τ₀ τ) (by positivity : 0 < ε / 2),
    eventually_rpow_neg_lt (a := 2 / 3 - ε₁) (c := τ' / 2) (by linarith) (by positivity)]
    with n n1 n2 n3 n4
  have n0 : (0 : ℝ) < n := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have e1 : (n : ℝ) ^ ε₁ = (n : ℝ) ^ (ε₁ / 2) * (n : ℝ) ^ (ε₁ / 2) := by
      rw [← Real.rpow_add n0]; ring_nf
    rw [e1, ← mul_assoc]
    refine le_mul_of_one_le_left (by positivity) ?_
    calc (1 : ℝ) = cntRate τ₀ τ * (cntRate τ₀ τ)⁻¹ := (mul_inv_cancel₀ hr.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left n2 hr.le
  · rw [show -(2 / 3) + ε₁ = -(2 / 3 - ε₁) by ring]
    exact n4.le
  · calc rigC τ₀ τ * (n : ℝ) ^ (2 * ε₁) ≤ (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) :=
          mul_le_mul n3 (Real.rpow_le_rpow_of_exponent_le n1 (by linarith)) (by positivity)
            (by positivity)
      _ = _ := by rw [← Real.rpow_add n0]; ring_nf

variable [∀ n, IsProbabilityMeasure (μ n)]



end AnisotropicLocalLaws
