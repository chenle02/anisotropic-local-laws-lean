import AnisotropicLocalLaws.LinearAlgebra.IteratedDerivLinear

/-! # Continuous linear matrix evaluation

`matrixBilinearLinear` evaluates a matrix between two fixed coordinate vectors.
`matrixBilinearCLM` gives the same bilinear expression as a continuous real linear map.
-/


open scoped Matrix Matrix.Norms.L2Operator BigOperators

set_option maxHeartbeats 800000

namespace AnisotropicLocalLaws

noncomputable def matrixBilinearLinear
    {ι : Type*} [Fintype ι] (v y : ι → ℂ) : Matrix ι ι ℂ →ₗ[ℝ] ℂ where
  toFun G := v ⬝ᵥ (G*ᵥy)
  map_add' P Q := by simp [Matrix.add_mulVec, dotProduct_add]
  map_smul' c P := by simp [Matrix.smul_mulVec, dotProduct_smul]

noncomputable def matrixBilinearCLM
    {ι : Type*} [Fintype ι] (v y : ι → ℂ) : Matrix ι ι ℂ →L[ℝ] ℂ :=
  (matrixBilinearLinear v y).toContinuousLinearMap

theorem matrixBilinearCLM_apply
    {ι : Type*} [Fintype ι] (v y : ι → ℂ) (G : Matrix ι ι ℂ) :
    matrixBilinearCLM v y G = v ⬝ᵥ (G*ᵥy) := rfl

end AnisotropicLocalLaws
