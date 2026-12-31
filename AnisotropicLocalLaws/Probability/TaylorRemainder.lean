import AnisotropicLocalLaws.Probability.MomentHolder

/-! # A Taylor remainder bound

`taylor_remainder_of_contDiff` bounds the remainder after degree `j` for a
complex-valued function of class `C^(j + 1)` on the real line.
A bound on the next derivative on `[-q, q]` gives a bound by `S |t|^(j + 1)`.
-/

open Finset
open scoped BigOperators

namespace AnisotropicLocalLaws

open AnisotropicLocalLaws.MomentHolder

/-- **Taylor's remainder**, crude form, for `g` of class `C^{j+1}`: if `‖g^{(j+1)}‖ ≤ S` on
`[-q, q]`, then `‖g(t) - T_j g(t)‖ ≤ S |t|^{j+1}` for `|t| ≤ q`. -/
theorem taylor_remainder_of_contDiff (j : ℕ) :
    ∀ (g : ℝ → ℂ), ContDiff ℝ ((j + 1 : ℕ) : WithTop ℕ∞) g →
      ∀ (q S : ℝ), (∀ s, |s| ≤ q → ‖iteratedDeriv (j + 1) g s‖ ≤ S) →
        ∀ t, |t| ≤ q → ‖g t - taylorAt g j t‖ ≤ S * |t| ^ (j + 1) := by
  induction j with
  | zero =>
    intro g hg q S hS t ht
    have hdiff : Differentiable ℝ g := hg.differentiable (by simp)
    have hseg : ∀ x ∈ Set.uIcc (0 : ℝ) t, |x| ≤ q := fun x hx =>
      (abs_le_of_mem_uIcc_zero hx).trans ht
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) t,
        HasDerivWithinAt g (deriv g x) (Set.uIcc (0 : ℝ) t) x := fun x _ =>
      (hdiff x).hasDerivAt.hasDerivWithinAt
    have hb : ∀ x ∈ Set.uIcc (0 : ℝ) t, ‖deriv g x‖ ≤ S := by
      intro x hx
      have := hS x (hseg x hx)
      rwa [zero_add, iteratedDeriv_one] at this
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_uIcc 0 t)
      Set.left_mem_uIcc Set.right_mem_uIcc
    rw [taylorAt]
    simpa [Real.norm_eq_abs] using h
  | succ j ih =>
    intro g hg q S hS t ht
    have hg' : ContDiff ℝ (((j + 1 : ℕ) : WithTop ℕ∞) + 1) g := by exact_mod_cast hg
    have hdiff : Differentiable ℝ g := hg'.differentiable (by simp)
    have hg1 : ContDiff ℝ ((j + 1 : ℕ) : WithTop ℕ∞) (deriv g) := hg'.deriv'
    have hS1 : ∀ s, |s| ≤ q → ‖iteratedDeriv (j + 1) (deriv g) s‖ ≤ S := by
      intro s hs
      have := hS s hs
      rwa [iteratedDeriv_succ'] at this
    have hseg : ∀ x ∈ Set.uIcc (0 : ℝ) t, |x| ≤ |t| := fun x hx =>
      abs_le_of_mem_uIcc_zero hx
    set e : ℝ → ℂ := fun s => g s - taylorAt g (j + 1) s
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) t,
        HasDerivWithinAt e (deriv g x - taylorAt (deriv g) j x) (Set.uIcc (0 : ℝ) t) x :=
      fun x _ => ((hdiff x).hasDerivAt.sub (hasDerivAt_taylorAt g j x)).hasDerivWithinAt
    have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0 (by
      rw [abs_zero]; exact (abs_nonneg t).trans ht))
    have hb : ∀ x ∈ Set.uIcc (0 : ℝ) t,
        ‖deriv g x - taylorAt (deriv g) j x‖ ≤ S * |t| ^ (j + 1) := by
      intro x hx
      have hx1 := hseg x hx
      exact (ih (deriv g) hg1 q S hS1 x (hx1.trans ht)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx1 _) hS0)
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_uIcc 0 t)
      Set.left_mem_uIcc Set.right_mem_uIcc
    have he0 : e 0 = 0 := by simp [e, taylorAt_zero]
    rw [he0, sub_zero, sub_zero, Real.norm_eq_abs] at h
    calc ‖g t - taylorAt g (j + 1) t‖ = ‖e t‖ := rfl
      _ ≤ S * |t| ^ (j + 1) * |t| := h
      _ = S * |t| ^ (j + 1 + 1) := by ring

end AnisotropicLocalLaws
