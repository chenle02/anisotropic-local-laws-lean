import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Module.FiniteDimension
import AnisotropicLocalLaws.LinearAlgebra.BlockProxy
import AnisotropicLocalLaws.LinearAlgebra.ResolventCalculus

/-! # Residual derivatives and resolvent smoothness

`calculusResidual` defines the residual associated with a continuous linear map.
`residual_first_derivative` computes its derivative along a resolvent curve.
`resolvent_chain_contDiff` proves smoothness from the resolvent derivative identity.
-/


open scoped Matrix Matrix.Norms.L2Operator BigOperators

set_option maxHeartbeats 800000

namespace AnisotropicLocalLaws

section Generic
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- The trace-only residual; no exchange covariance is silently inserted. -/
noncomputable def calculusResidual (S : 𝔸 →L[ℝ] 𝔸) (W G : 𝔸) : 𝔸 := W*G + S G*G

theorem residual_first_derivative
    (S : 𝔸 →L[ℝ] 𝔸) {w g : ℝ → 𝔸} (V : 𝔸) (h : ℝ)
    (hw : HasDerivAt w V h) (hg : HasDerivAt g (-g h*V*g h) h) :
    HasDerivAt (fun t => calculusResidual S (w t) (g t))
      (V*g h - calculusResidual S (w h) (g h)*V*g h - S (g h*V*g h)*g h) h := by
  have hs := S.hasFDerivAt.comp_hasDerivAt h hg
  dsimp only [Function.comp_def] at hs
  have hh := (hw.fun_mul hg).fun_add (hs.fun_mul hg)
  apply hh.congr_deriv
  simp only [calculusResidual, neg_mul, mul_neg, map_neg, add_mul, mul_assoc]
  abel

theorem resolvent_chain_contDiff {g : ℝ → 𝔸} {V : 𝔸}
    (hg : ∀ h, HasDerivAt g (-g h*V*g h) h) (k : ℕ) :
    ContDiff ℝ k g := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro m hm h
  rw [iteratedDeriv_resolvent_chain hg m]
  exact ((hasDerivAt_resolvent_chain hg m h).fun_const_smul
    ((-1 : ℝ)^m * (Nat.factorial m : ℝ))).differentiableAt

end Generic

end AnisotropicLocalLaws
