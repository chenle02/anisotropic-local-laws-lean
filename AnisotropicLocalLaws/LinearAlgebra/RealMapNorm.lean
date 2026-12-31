import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import AnisotropicLocalLaws.SampleNorm.NormBound

/-! # Real and complex operator norm comparison

`norm_le_norm_map_ofReal` compares a real matrix with its complexification.
Its real Euclidean operator norm is at most the complex Euclidean operator norm.
-/


namespace AnisotropicLocalLaws.RealMapNorm

open scoped Matrix Matrix.Norms.L2Operator
open Matrix MeasureTheory Filter ProbabilityTheory


/-! ### Real and complex operator norms -/

section Bridge

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] in
/-- The real Euclidean operator norm is at most the norm of the complexification. -/
theorem norm_le_norm_map_ofReal (Y : Matrix ι κ ℝ) : ‖Y‖ ≤ ‖Y.map Complex.ofReal‖ := by
  rw [Matrix.l2_opNorm_def (A := Y)]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  set xc : EuclideanSpace ℂ κ := WithLp.toLp 2 (fun j => ((x j : ℝ) : ℂ))
  have h := Matrix.l2_opNorm_mulVec (Y.map Complex.ofReal) xc
  have e1 : ‖xc‖ = ‖x‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp [xc, Complex.norm_real]
  have e2 : ‖(EuclideanSpace.equiv ι ℂ).symm ((Y.map Complex.ofReal) *ᵥ xc)‖
      = ‖((toEuclideanLin (𝕜 := ℝ) (m := ι) (n := κ)).trans
          LinearMap.toContinuousLinearMap Y) x‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [xc, Matrix.mulVec, dotProduct, Matrix.toLpLin_apply]
    simp_rw [← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
  rw [e1, e2] at h
  exact h

end Bridge


end AnisotropicLocalLaws.RealMapNorm
