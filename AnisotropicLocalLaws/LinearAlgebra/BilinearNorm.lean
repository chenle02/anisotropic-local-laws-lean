import AnisotropicLocalLaws.LinearAlgebra.EuclideanNorm
import AnisotropicLocalLaws.LinearAlgebra.MatrixBilinear

/-! # Bilinear bounds and averaged residual derivatives

`averagedQ` defines a matrix expression associated with the residual and a test matrix.
`averaged_trace_hasDerivAt` computes the corresponding trace derivative.
`bilinear_norm_le_euclidean` bounds a complex bilinear pairing by Euclidean norms.
-/

open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section Generic
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

noncomputable def averagedForcing (S : 𝔸 →L[ℝ] 𝔸) (T W G : 𝔸) : 𝔸 :=
  T*W + T*S G + S (G*T)

noncomputable def averagedQ (c : ℝ) (S : 𝔸 →L[ℝ] 𝔸) (T W G : 𝔸) : 𝔸 :=
  c • (G*averagedForcing S T W G*G)

theorem averagedQ_residual (c : ℝ) (S : 𝔸 →L[ℝ] 𝔸) (T W G : 𝔸) :
    averagedQ c S T W G =
      c • (G*T*calculusResidual S W G + G*S (G*T)*G) := by
  simp only [averagedQ, averagedForcing, calculusResidual, mul_add, add_mul, mul_assoc]

theorem averagedForcing_hasDerivAt (S : 𝔸 →L[ℝ] 𝔸) (T V : 𝔸)
    {w g : ℝ → 𝔸} (h : ℝ) (hw : HasDerivAt w V h)
    (hg : HasDerivAt g (-g h*V*g h) h) :
    HasDerivAt (fun t => averagedForcing S T (w t) (g t))
      (T*V - T*S (g h*V*g h) - S (g h*V*g h*T)) h := by
  have hs := S.hasFDerivAt.comp_hasDerivAt h hg
  have hst := S.hasFDerivAt.comp_hasDerivAt h (hg.mul_const T)
  have hh := ((hw.const_mul T).fun_add (hs.const_mul T)).fun_add hst
  simpa only [averagedForcing, Function.comp_def, neg_mul, map_neg, mul_neg,
    sub_eq_add_neg] using hh

theorem averagedQ_hasDerivAt (c : ℝ) (S : 𝔸 →L[ℝ] 𝔸) (T V : 𝔸)
    {w g : ℝ → 𝔸} (h : ℝ) (hw : HasDerivAt w V h)
    (hg : HasDerivAt g (-g h*V*g h) h) :
    HasDerivAt (fun t => averagedQ c S T (w t) (g t))
      (-g h*V*averagedQ c S T (w h) (g h) -
        averagedQ c S T (w h) (g h)*V*g h +
        c • (g h*(T*V-T*S (g h*V*g h)-S (g h*V*g h*T))*g h)) h := by
  have hf := averagedForcing_hasDerivAt S T V h hw hg
  have hh := ((hg.fun_mul hf).fun_mul hg).fun_const_smul c
  apply hh.congr_deriv
  simp only [averagedQ, mul_smul_comm, smul_mul_assoc, smul_add, smul_neg,
    add_mul, neg_mul, mul_neg, mul_assoc, sub_eq_add_neg]
  abel

end Generic

section Trace
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem averaged_trace_derivative_algebra
    (c : ℝ) (S : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ)
    (hS : ∀ R U, Matrix.trace (S R*U) = Matrix.trace (R*S U))
    (T W G V : Matrix ι ι ℂ) :
    c • Matrix.trace ((V*G-calculusResidual S W G*V*G-S (G*V*G)*G)*T) =
      c • Matrix.trace (V*G*T) - Matrix.trace (V*averagedQ c S T W G) := by
  have hpair : Matrix.trace (S (G*V*G)*G*T) = Matrix.trace (V*G*S (G*T)*G) := by
    rw [mul_assoc, hS]
    simpa only [mul_assoc] using Matrix.trace_mul_comm G (V*G*S (G*T))
  have hcycle : Matrix.trace (calculusResidual S W G*V*G*T) =
      Matrix.trace (V*(G*T*calculusResidual S W G)) := by
    rw [mul_assoc, mul_assoc, Matrix.trace_mul_comm, mul_assoc]
  simp only [sub_mul, Matrix.trace_sub]
  rw [hpair, hcycle, averagedQ_residual]
  simp only [mul_smul_comm, Matrix.trace_smul,
    Matrix.mul_add, Matrix.trace_add, smul_sub, smul_add, mul_assoc]
  abel

theorem averaged_trace_hasDerivAt
    (c : ℝ) (S : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ)
    (hS : ∀ R U, Matrix.trace (S R*U) = Matrix.trace (R*S U))
    (T V : Matrix ι ι ℂ) {w g : ℝ → Matrix ι ι ℂ} (h : ℝ)
    (hw : HasDerivAt w V h) (hg : HasDerivAt g (-g h*V*g h) h) :
    HasDerivAt (fun t => c • Matrix.trace (calculusResidual S (w t) (g t)*T))
      (c • Matrix.trace (V*g h*T) - Matrix.trace (V*averagedQ c S T (w h) (g h))) h := by
  let tr := (Matrix.traceLinearMap ι ℝ ℂ).toContinuousLinearMap
  have hd := (residual_first_derivative S V h hw hg).mul_const T
  have ht := (tr.hasFDerivAt.comp_hasDerivAt h hd).fun_const_smul c
  change HasDerivAt (fun t => c • Matrix.trace (calculusResidual S (w t) (g t)*T))
    (c • Matrix.trace ((V*g h-calculusResidual S (w h) (g h)*V*g h-
      S (g h*V*g h)*g h)*T)) h at ht
  rw [averaged_trace_derivative_algebra c S hS] at ht
  exact ht

end Trace

theorem euclideanNorm_star {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    euclideanNorm (star v) = euclideanNorm v := by
  apply (sq_eq_sq₀ (euclideanNorm_nonneg _) (euclideanNorm_nonneg _)).mp
  simp [euclideanNorm, EuclideanSpace.norm_sq_eq]

theorem bilinear_norm_le_euclidean {ι : Type*} [Fintype ι] (v w : ι → ℂ) :
    ‖v ⬝ᵥ w‖ ≤ euclideanNorm v * euclideanNorm w := by
  have hh := dotProduct_norm_le_euclidean (star v) w
  change ‖star (star v) ⬝ᵥ w‖ ≤ euclideanNorm (star v)*euclideanNorm w at hh
  simpa only [star_star, euclideanNorm_star] using hh

end AnisotropicLocalLaws
