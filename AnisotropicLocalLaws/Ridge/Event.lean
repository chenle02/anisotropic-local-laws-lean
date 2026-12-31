import AnisotropicLocalLaws.Ridge.Reduction
import AnisotropicLocalLaws.SampleNorm.Interpolation

/-! # Norm of the negative part

`norm_negPart_le` bounds the operator norm of the negative part of a real symmetric matrix
by the norm of the matrix itself.
-/

open MeasureTheory Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator BigOperators MatrixOrder

namespace AnisotropicLocalLaws

/-- `‖A₋‖ ≤ ‖A‖` for a real symmetric matrix. -/
theorem norm_negPart_le {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : Mᵀ = M) :
    ‖cx M⁻‖ ≤ ‖cx M‖ := by
  have hs : IsSelfAdjoint M := hM
  have h1 : M⁺ - M⁻ = M := CFC.posPart_sub_negPart M hs
  have h2 : M⁺ * M⁻ = 0 := CFC.posPart_mul_negPart M
  have h3 : (M⁻)ᵀ = M⁻ := (Matrix.nonneg_iff_posSemidef.mp (CFC.negPart_nonneg M)).1
  have h4 : M * M⁻ = -(M⁻ * M⁻) := by
    calc M * M⁻ = (M⁺ - M⁻) * M⁻ := by rw [h1]
      _ = _ := by rw [sub_mul, h2, zero_sub]
  have h5 : cx M * cx M⁻ = -(cx M⁻ * cx M⁻) := by
    rw [← cx_mul, ← cx_mul, h4]
    ext i j
    simp
  have hH : (cx M⁻)ᴴ = cx M⁻ := real_symmetric_matrix_hermitian _ h3
  have h6 := Matrix.l2_opNorm_conjTranspose_mul_self (cx M⁻)
  rw [hH, ← norm_neg, ← h5] at h6
  have h7 := norm_mul_le (cx M) (cx M⁻)
  rw [h6] at h7
  rcases (norm_nonneg (cx M⁻)).eq_or_lt with h | h
  · rw [← h]; exact norm_nonneg _
  · exact le_of_mul_le_mul_right h7 h

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {p : ℕ → ℕ} {A : ∀ n, Matrix (Fin n) (Fin n) ℝ}
  {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ} {χ : ℕ → ℝ} {C4 cχ τ τ₀ : ℝ}

end AnisotropicLocalLaws
