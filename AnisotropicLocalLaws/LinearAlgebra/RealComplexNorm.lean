import Mathlib
import AnisotropicLocalLaws.LinearAlgebra.Frobenius
import AnisotropicLocalLaws.Stieltjes.LocalCount

/-! # Complexification and Euclidean operator bounds

`sumsq_mulVec_le` bounds the squared Euclidean norm of a real matrix-vector product.
`norm_map_ofReal_le` shows that complexification does not increase the operator norm.
-/


namespace AnisotropicLocalLaws.RealComplexNorm

open Matrix Polynomial
open scoped Matrix.Norms.L2Operator BigOperators

section Operator

theorem toCLM_apply {𝕜 V W : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    [NormedAddCommGroup W] [NormedSpace 𝕜 W] (f : V →ₗ[𝕜] W) (x : V) :
    LinearMap.toContinuousLinearMap f x = f x := rfl
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

end Operator

section Compose
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open AnisotropicLocalLaws.Frobenius

theorem sumsq_mulVec_le {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]
    (M : Matrix m k ℝ) (a : k → ℝ) :
    ∑ i, ((M *ᵥ a) i) ^ 2 ≤ ‖M‖ ^ 2 * ∑ j, (a j) ^ 2 := by
  have h := Matrix.l2_opNorm_mulVec M ((EuclideanSpace.equiv k ℝ).symm a)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
  simpa [Real.norm_eq_abs, sq_abs] using hsq

/-- Complexification does not increase the operator norm. -/
theorem norm_map_ofReal_le {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]
    (M : Matrix m k ℝ) : ‖M.map Complex.ofReal‖ ≤ ‖M‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  set a : k → ℝ := fun j => (v j).re
  set c : k → ℝ := fun j => (v j).im
  have hre : ∀ i, ((M.map Complex.ofReal) *ᵥ (WithLp.ofLp v)) i
      = ((M *ᵥ a) i : ℂ) + ((M *ᵥ c) i : ℂ) * Complex.I := by
    intro i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, a, c, Complex.ofReal_sum,
      Complex.ofReal_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [← Complex.re_add_im (v j)]
    ring
  have hx : ‖v‖ ^ 2 = ∑ j, (a j) ^ 2 + ∑ j, (c j) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hy : ‖((toEuclideanLin (𝕜 := ℂ)).trans LinearMap.toContinuousLinearMap
      (M.map Complex.ofReal)) v‖ ^ 2 = ∑ i, ((M *ᵥ a) i) ^ 2 + ∑ i, ((M *ᵥ c) i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i => ?_
    intro _
    simp only [LinearEquiv.trans_apply, toCLM_apply,
      Matrix.toLpLin_apply, PiLp.toLp_apply]
    rw [hre i, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
    ring
  rw [hy, mul_pow, hx, mul_add]
  exact add_le_add (sumsq_mulVec_le M a) (sumsq_mulVec_le M c)

end Compose


end AnisotropicLocalLaws.RealComplexNorm
