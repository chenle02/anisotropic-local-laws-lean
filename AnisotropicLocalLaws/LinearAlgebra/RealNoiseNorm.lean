import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Measure.Real
import AnisotropicLocalLaws.LinearAlgebra.BilinearNorm
import AnisotropicLocalLaws.LinearAlgebra.ProjectedDiagonal

/-! # Energy and norm of the symmetric noise matrix

`realNoiseMatrix_mulVec_energy` splits noise energy into its two active blocks.
`realNoiseMatrix_opNorm_le` bounds the noise matrix by the rectangular matrix norm.
`real_realNoiseMatrix_opNorm_le` gives the bound for real data.
-/


open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws.RealNoiseNorm

open AnisotropicLocalLaws MeasureTheory Set Finset

/-! ### Noise energy and norm -/

section Residual

variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]

omit [DecidableEq p] [DecidableEq n] in
/-- Squared-energy identity for the noise block:
`‖W v‖² = ‖Xᵀ v₁‖² + ‖X v₀‖²`, where `v₀` is the physical block and `v₁` the
first auxiliary block. -/
theorem realNoiseMatrix_mulVec_energy
    (X : Matrix n p ℂ) (v : p ⊕ (n ⊕ n) → ℂ) :
    vectorEnergy (realNoiseMatrix X *ᵥ v) =
      vectorEnergy (Xᵀ *ᵥ (fun i => v (Sum.inr (Sum.inl i)))) +
        vectorEnergy (X *ᵥ (v ∘ Sum.inl)) := by
  simp [vectorEnergy, realNoiseMatrix, rowPair, colPair, Matrix.mulVec, dotProduct,
    Fintype.sum_sum_type, Matrix.fromBlocks]

/-- `‖W‖ ≤ ‖X‖` for the noise block, under `Xᴴ = Xᵀ` (true for real data). -/
theorem realNoiseMatrix_opNorm_le
    (X : Matrix n p ℂ) (hX : Xᴴ = Xᵀ) : ‖realNoiseMatrix X‖ ≤ ‖X‖ := by
  apply matrix_norm_le_of_energy _ _ (norm_nonneg X)
  intro v
  have hT : ‖Xᵀ‖ ≤ ‖X‖ := by rw [← hX, Matrix.l2_opNorm_conjTranspose]
  have h1 := vectorEnergy_mulVec_le Xᵀ (fun i => v (Sum.inr (Sum.inl i))) ‖X‖
    (norm_nonneg _) hT
  have h2 := vectorEnergy_mulVec_le X (v ∘ Sum.inl) ‖X‖ (norm_nonneg _) le_rfl
  have hv : vectorEnergy v = vectorEnergy (v ∘ Sum.inl) +
      (vectorEnergy (fun i => v (Sum.inr (Sum.inl i))) +
        vectorEnergy (fun i => v (Sum.inr (Sum.inr i)))) := by
    simp [vectorEnergy, Fintype.sum_sum_type]
  have h3 := vectorEnergy_nonneg (fun i => v (Sum.inr (Sum.inr i)))
  rw [realNoiseMatrix_mulVec_energy, hv]
  have hs : (0 : ℝ) ≤ ‖X‖ ^ 2 := sq_nonneg _
  nlinarith

/-- Real-data form of `realNoiseMatrix_opNorm_le`. -/
theorem real_realNoiseMatrix_opNorm_le (X : Matrix n p ℝ) :
    ‖realNoiseMatrix (X.map Complex.ofReal)‖ ≤ ‖X.map Complex.ofReal‖ :=
  realNoiseMatrix_opNorm_le _ (real_matrix_adjoint_transpose X)

end Residual


end AnisotropicLocalLaws.RealNoiseNorm
