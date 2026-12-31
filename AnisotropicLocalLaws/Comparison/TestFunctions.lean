import AnisotropicLocalLaws.Comparison.Taylor

/-! # Smooth resolvent moment observables

`J_entry_contDiff5` proves fivefold continuous differentiability in all real matrix entries.
`imJ_pow_contDiff5` treats powers of scaled diagonal imaginary parts.
`mn_sub_pow_contDiff5` treats even norm powers of a centered normalized trace.
-/


open scoped Matrix Matrix.Norms.L2Operator

namespace AnisotropicLocalLaws

variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ} {z : ℂ}

theorem J_entry_contDiff5 (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (a b : Idx p n) :
    ContDiff ℝ 5 fun M : Matrix n p ℝ => Jmat B A z M a b :=
  (Matrix.entryLinearMap ℝ ℂ a b).toContinuousLinearMap.contDiff.comp
    (contDiff_infty.mp (J_contDiff_matrix (n := n) (p := p) hB hA hz) 5)

/-- Powers of a diagonal imaginary part divided by any fixed real constant are five
times continuously differentiable in the real matrix entries. -/
theorem imJ_pow_contDiff5 (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (a : Idx p n) (c : ℝ)
    (l : ℕ) : ContDiff ℝ 5 fun M : Matrix n p ℝ => ((Jmat B A z M a a).im / c) ^ l :=
  ((Complex.imCLM.contDiff.comp (J_entry_contDiff5 hB hA hz a a)).div_const c).pow l

/-- `|m_n - m|^(2l)`, with `m` a fixed number. -/
theorem mn_sub_pow_contDiff5 (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (m : ℂ) (l : ℕ) :
    ContDiff ℝ 5 fun M : Matrix n p ℝ => ‖mn B A z M - m‖ ^ (2 * l) := by
  have h : ContDiff ℝ 5 fun M : Matrix n p ℝ => mn B A z M - m :=
    (contDiff_const.mul (ContDiff.sum fun i _ =>
      J_entry_contDiff5 hB hA hz (Sum.inl i) (Sum.inl i))).sub contDiff_const
  simp only [pow_mul]
  exact (h.norm_sq ℝ).pow l

end AnisotropicLocalLaws
