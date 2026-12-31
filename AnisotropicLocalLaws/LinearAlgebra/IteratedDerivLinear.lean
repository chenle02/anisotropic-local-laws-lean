import AnisotropicLocalLaws.LinearAlgebra.ResolventChain

/-! # Iterated derivatives under linear evaluation

`iteratedDeriv_continuousLinear_apply` commutes iterated real derivatives with evaluation.
The evaluating map is continuous linear, and each derivative is assumed differentiable.
-/


open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

/-- Continuous linear evaluation commutes with iterated derivatives
when the iterates are differentiable. -/
theorem iteratedDeriv_continuousLinear_apply
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (f : ℝ → E)
    (hf : ∀ k x, DifferentiableAt ℝ (iteratedDeriv k f) x) (k : ℕ) :
    iteratedDeriv k (fun x => L (f x)) = fun x => L (iteratedDeriv k f x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    simpa only [Function.comp_def, iteratedDeriv_succ] using
      (L.hasFDerivAt.comp_hasDerivAt x (hf k x).hasDerivAt).deriv

end AnisotropicLocalLaws
