import AnisotropicLocalLaws.Ridge.AnyThreshold
import AnisotropicLocalLaws.Ridge.Support

/-! # Ridge approximation under positivity

`ridge_regularized_of_model` gives analytic identities, scalar equations and stochastic bounds
for the ridge inverse under the standing assumptions and a positive lower bound.
The deterministic support gap is a consequence of these hypotheses.
-/

open MeasureTheory Filter Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators MatrixOrder

universe u

namespace AnisotropicLocalLaws

variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {p : ℕ → ℕ} {Sg V : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χ : ℕ → ℝ} {τ₀ C4 cχ τ : ℝ}

/-- Under the standing assumptions, positive definite covariance and penalty, an inverse
covariance bound and ridge positivity, analytic identities and three stochastic estimates
hold for the regularized inverse. The deterministic norm constant uses `min τ (1/2)`. -/
theorem ridge_regularized_of_model [∀ n, IsProbabilityMeasure (μ n)]
    (H : ModelSeq μ p (fun n => ridgeB (CFC.sqrt (Sg n)) (V n)) A Z χ τ₀ C4 cχ)
    (hS : ∀ n, (Sg n).PosDef) (hV : ∀ n, (V n).PosDef) (hτ : 0 < τ)
    (hSi : ∀ n, ‖cx (Sg n)⁻¹‖ ≤ τ₀⁻¹)
    (hpos : ∀ n : ℕ, 1 ≤ n → 2 * τ ≤ lamMin (V n) * ‖cx (Sg n)‖⁻¹ -
      ‖cx (A n)⁻‖ * (1 + √((p n : ℝ) / n)) ^ 2) :
    (∀ n : ℕ, 1 ≤ n →
      let Bv := ridgeB (CFC.sqrt (Sg n)) (V n)
      let m₀ := ridgeM0 Bv (A n)
      let q₀ := ridgeQ0 Bv (A n)
      (∀ z : ℂ, 0 < z.im → mExt Bv (A n) z = mdet Bv (A n) z ∧
        qExt Bv (A n) z = phi (A n) (mdet Bv (A n) z)) ∧
      (∀ z : ℂ, ‖z‖ < τ → DifferentiableAt ℂ (mExt Bv (A n)) z) ∧
      (∀ z : ℂ, ‖z‖ < min τ 1 / 2 → DifferentiableAt ℂ (qExt Bv (A n)) z) ∧
      mExt Bv (A n) 0 = (m₀ : ℂ) ∧ qExt Bv (A n) 0 = (q₀ : ℂ) ∧
      IsUnit (1 + m₀ • A n) ∧ IsUnit (V n + q₀ • Sg n) ∧
      m₀ = (n : ℝ)⁻¹ * Matrix.trace (Sg n * (V n + q₀ • Sg n)⁻¹) ∧
      q₀ = (n : ℝ)⁻¹ * Matrix.trace (A n * (1 + m₀ • A n)⁻¹) ∧
      cx (ridgeQbar (Sg n) (V n) q₀) =
        cx (CFC.sqrt (Sg n))⁻¹ * MExt Bv (A n) 0 * cx (CFC.sqrt (Sg n))⁻¹ ∧
      ‖cx (ridgeQbar (Sg n) (V n) q₀)‖ ≤
        τ₀⁻¹ * Kext (min τ (1 / 2)) τ₀ (min τ (1 / 2) / 2)) ∧
    (WHP μ fun n => {ω | IsUnit (CFC.sqrt (Sg n) * (Z n ω)ᵀ * A n * Z n ω * CFC.sqrt (Sg n) + V n) ∧
      ‖cx (ridgeQ (CFC.sqrt (Sg n)) (V n) (A n) (Z n ω))‖ ≤ (τ₀ * τ)⁻¹}) ∧
    ODomMat μ (U := fun _ => Unit) (I := fun n => Fin (p n)) (fun n _ ω =>
      cx (ridgeQ (CFC.sqrt (Sg n)) (V n) (A n) (Z n ω) -
        ridgeQbar (Sg n) (V n) (ridgeQ0 (ridgeB (CFC.sqrt (Sg n)) (V n)) (A n))))
      (fun n _ _ => χ n + (n : ℝ) ^ (-(1 / 2 : ℝ))) ∧
    SDom μ (U := fun n => {W : Matrix (Fin (p n)) (Fin (p n)) ℝ // ‖cx W‖ ≤ 1})
      (fun n W ω => |(p n : ℝ)⁻¹ * Matrix.trace ((ridgeQ (CFC.sqrt (Sg n)) (V n) (A n) (Z n ω) -
        ridgeQbar (Sg n) (V n) (ridgeQ0 (ridgeB (CFC.sqrt (Sg n)) (V n)) (A n))) * W.1)|)
      (fun n _ _ => χ n + (n : ℝ) ^ (-(1 / 2 : ℝ))) ∧
    SDom μ (U := fun _ => Unit) (fun n _ ω => |(p n : ℝ)⁻¹ * Matrix.trace
      ((ridgeQ (CFC.sqrt (Sg n)) (V n) (A n) (Z n ω) -
        ridgeQbar (Sg n) (V n) (ridgeQ0 (ridgeB (CFC.sqrt (Sg n)) (V n)) (A n))) * Sg n)|)
      (fun n _ _ => (n : ℝ)⁻¹) := by
  apply ridge_regularized_any_tau H hS hV hτ hSi hpos
  intro n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpp : 0 < p n := by
    exact_mod_cast (mul_pos H.tau_pos hn').trans_le (H.aspect_low n)
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Fin (p n)) := ⟨⟨0, hpp⟩⟩
  have hp : 2 * τ ≤ lamMin (V n) * ‖cx (Sg n)‖⁻¹ -
      ‖cx (A n)⁻‖ * (1 + √((Fintype.card (Fin (p n)) : ℝ) /
        Fintype.card (Fin n))) ^ 2 := by
    simpa only [Fintype.card_fin] using hpos n hn
  exact (by linarith : τ ≤ 2 * τ).trans
    (ridge_support (hS n) (hV n) (H.symm_A n) hp).2

end AnisotropicLocalLaws
