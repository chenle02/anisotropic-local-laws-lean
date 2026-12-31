import AnisotropicLocalLaws.Probability.CumulantExpansion

/-! # Complexification of real derivatives

`iteratedDeriv_ofReal_comp` identifies the iterated derivatives of a real function
viewed as complex-valued with the complex embeddings of its real derivatives.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

namespace AnisotropicLocalLaws

/-- The derivatives of `t ↦ (g(t) : ℂ)` are those of `g`, for `g` of class `C^k`. -/
theorem iteratedDeriv_ofReal_comp (k : ℕ) : ∀ (g : ℝ → ℝ), ContDiff ℝ (k : WithTop ℕ∞) g →
    iteratedDeriv k (fun t => (g t : ℂ)) = fun t => ((iteratedDeriv k g t : ℝ) : ℂ) := by
  induction k with
  | zero =>
    intro g _
    simp
  | succ k ih =>
    intro g hg
    have hg' : ContDiff ℝ ((k : WithTop ℕ∞) + 1) g := by exact_mod_cast hg
    have hdiff : Differentiable ℝ g := hg'.differentiable (by simp)
    have hd : deriv (fun t => (g t : ℂ)) = fun t => ((deriv g t : ℝ) : ℂ) :=
      funext fun t => ((hdiff t).hasDerivAt.ofReal_comp).deriv
    rw [iteratedDeriv_succ', hd, ih (deriv g) hg'.deriv']
    funext t
    rw [iteratedDeriv_succ']

end AnisotropicLocalLaws
