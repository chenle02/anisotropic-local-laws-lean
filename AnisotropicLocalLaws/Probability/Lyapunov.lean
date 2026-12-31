import Mathlib
import AnisotropicLocalLaws.LinearAlgebra.InverseTranspose
import AnisotropicLocalLaws.LinearAlgebra.RealNoiseNorm
import AnisotropicLocalLaws.Probability.CumulantRecursion
import AnisotropicLocalLaws.Probability.LeibnizCount

/-! # Lyapunov inequality and exponential integrability

`lyapunov` compares moments of a bounded nonnegative variable on a probability space.
`zero_mem_interior_expSet` places zero in the interior of the exponential integrability
set for a bounded measurable real variable under a finite measure.
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator

set_option autoImplicit false

namespace AnisotropicLocalLaws.Lyapunov

/-! ### Moments of bounded variables -/

section Probability

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- For a bounded measurable nonnegative variable on a probability space,
`E Y^j ≤ (E Y^N)^(j/N)` when `j ≤ N` and `N > 0`. -/
theorem lyapunov [IsProbabilityMeasure μ] (Y : Ω → ℝ) (c : ℝ) (hY0 : ∀ ω, 0 ≤ Y ω)
    (hYc : ∀ ω, Y ω ≤ c) (hYm : AEStronglyMeasurable Y μ) {j N : ℕ} (hN : 0 < N)
    (hj : j ≤ N) :
    ∫ ω, Y ω ^ j ∂μ ≤ (∫ ω, Y ω ^ N ∂μ) ^ ((j : ℝ) / N) := by
  have hbd : ∀ k : ℕ, Integrable (fun ω => Y ω ^ k) μ := fun k =>
    Integrable.of_bound (hYm.pow k) (c ^ k) (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hY0 ω) k)]
      exact pow_le_pow_left₀ (hY0 ω) (hYc ω) k)
  have hθ0 : 0 ≤ (j : ℝ) / N := by positivity
  have hθ1 : (j : ℝ) / N ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hN)]; exact_mod_cast hj
  have hcomp : ∀ ω, (Y ω ^ N) ^ ((j : ℝ) / N) = Y ω ^ j := by
    intro ω
    rw [← Real.rpow_natCast (Y ω) N, ← Real.rpow_mul (hY0 ω),
      mul_div_cancel₀ _ (by positivity : (N : ℝ) ≠ 0), Real.rpow_natCast]
  have hJ := ConcaveOn.le_map_integral (μ := μ) (Real.concaveOn_rpow hθ0 hθ1)
    (f := fun ω => Y ω ^ N) (Real.continuous_rpow_const hθ0).continuousOn isClosed_Ici
    (Filter.Eventually.of_forall fun ω => pow_nonneg (hY0 ω) N) (hbd N)
    (by simpa only [Function.comp_def, hcomp] using hbd j)
  simpa only [hcomp] using hJ

/-- For a bounded measurable real variable under a finite measure, zero lies
in the interior of the exponential integrability set. -/
theorem zero_mem_interior_expSet [IsFiniteMeasure μ] {X : Ω → ℝ} {q : ℝ}
    (hXm : AEStronglyMeasurable X μ) (hX : ∀ ω, |X ω| ≤ q) :
    (0 : ℝ) ∈ interior (integrableExpSet X μ) := by
  have huniv : integrableExpSet X μ = Set.univ := by
    ext t
    simp only [integrableExpSet, Set.mem_setOf_eq, Set.mem_univ, iff_true]
    refine Integrable.of_bound (Real.continuous_exp.comp_aestronglyMeasurable (hXm.const_mul t))
      (Real.exp (|t| * q))
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hX ω) (abs_nonneg t)
  rw [huniv, interior_univ]
  exact Set.mem_univ _

end Probability
























end AnisotropicLocalLaws.Lyapunov
