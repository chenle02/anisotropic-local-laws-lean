import AnisotropicLocalLaws.LocalLaw.Assumptions

/-! The assumptions can be satisfied at every size, with the same constants. -/

open AnisotropicLocalLaws

theorem assumptions_hold (r : ℝ → ℝ → ℕ) :
    ∀ n : ℕ, ∃ M : RowModel.{0} n, ModelAt M (1 / 2) 1 (1 / 2) r :=
  fun n => ⟨radModel n, radModel_modelAt (by norm_num) (by norm_num) le_rfl (by norm_num) le_rfl r n⟩
