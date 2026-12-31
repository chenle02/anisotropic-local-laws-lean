import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-! # Scalar kernel comparison and three-point moments

`projected_height_kernel_comparison` proves monotonicity of a scaled Poisson kernel in height.
`three_point_weights_nonnegative` gives nonnegative weights when `a b ≥ 1`.
`three_point_moment_identities` computes their total mass and first four moments.
-/

namespace AnisotropicLocalLaws

/-- For positive heights `eta ≤ eta0`, the scaled kernel
`eta² / (d² + eta²)` is at most its value at `eta0`. -/
theorem projected_height_kernel_comparison
    (d eta eta0 : ℝ) (heta : 0 < eta) (hetas : eta ≤ eta0) :
    eta ^ 2 / (d ^ 2 + eta ^ 2) ≤ eta0 ^ 2 / (d ^ 2 + eta0 ^ 2) := by
  have heta0 : 0 < eta0 := lt_of_lt_of_le heta hetas
  have hd : 0 < d ^ 2 + eta ^ 2 := by positivity
  have hd0 : 0 < d ^ 2 + eta0 ^ 2 := by positivity
  apply (div_le_div_iff₀ hd hd0).2
  have he : eta ^ 2 ≤ eta0 ^ 2 := by nlinarith
  have hp := mul_le_mul_of_nonneg_left he (sq_nonneg d)
  nlinarith

/-- The three-point weights are nonnegative for positive `a`, `b` with `a b ≥ 1`. -/
theorem three_point_weights_nonnegative
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : 1 ≤ a*b) :
    0 ≤ 1/(a*(a+b)) ∧ 0 ≤ 1-1/(a*b) ∧ 0 ≤ 1/(b*(a+b)) := by
  have hv : 1/(a*b) ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < a*b)).mpr
    simpa using hab
  constructor
  · positivity
  constructor
  · linarith
  · positivity

/-- The explicit three-point weights have total mass one and moments
`0`, `1`, `b - a`, and `a² - a b + b²` at the points `-a`, `0`, and `b`. -/
theorem three_point_moment_identities
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    1/(a*(a+b)) + (1-1/(a*b)) + 1/(b*(a+b)) = 1 ∧
    (-a)/(a*(a+b)) + b/(b*(a+b)) = 0 ∧
    (-a)^2/(a*(a+b)) + b^2/(b*(a+b)) = 1 ∧
    (-a)^3/(a*(a+b)) + b^3/(b*(a+b)) = b-a ∧
    (-a)^4/(a*(a+b)) + b^4/(b*(a+b)) = a^2-a*b+b^2 := by
  have han : a ≠ 0 := ne_of_gt ha
  have hbn : b ≠ 0 := ne_of_gt hb
  have hsn : a+b ≠ 0 := ne_of_gt (add_pos ha hb)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> field_simp [han, hbn, hsn] <;> ring



end AnisotropicLocalLaws
