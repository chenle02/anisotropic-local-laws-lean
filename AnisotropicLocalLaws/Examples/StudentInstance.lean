import AnisotropicLocalLaws.Examples.StudentModel

/-! # A concrete truncated Student model

`student_nonvacuous` constructs a square model with Student exponent five
and truncation parameter `1/20`, after modifying finitely many cutoffs.
It also gives positive tail mass and divergence of rescaled entry moments of order at least five.
-/

open MeasureTheory Filter Set
open scoped Matrix

namespace AnisotropicLocalLaws

/-- Square independent Student arrays with exponent five and truncation
parameter `1/20` give the stated model sequence after finitely many cutoff
changes, with positive tail mass and divergent rescaled moments of order at least five. -/
theorem student_nonvacuous :
    ∃ n₀ : ℕ,
      ModelSeq (arrMu (studentLaw 5) (fun n => n)) (fun n => n)
        (fun _ => 0) (fun _ => 1)
        (exZm (studentLaw 5) 5 (1 / 20) n₀ (arrY (fun n => n)))
        (fun n => (n : ℝ) ^ (-(1 / 2 : ℝ) + 2 / 5 + 1 / 20))
        (1 / 2) (exC4 (studentLaw 5)) (1 / 2 - 2 / 5 - 1 / 20) ∧
      (∀ n, n₀ ≤ n →
        exZm (studentLaw 5) 5 (1 / 20) n₀ (arrY (fun n => n)) n =
          exZ (studentLaw 5) 5 (1 / 20) (arrY (fun n => n)) n) ∧
      0 < (studentLaw 5).real {x | 1 < |x|} ∧
      ∀ k : ℝ, 5 ≤ k → ∀ B : ℝ, ∃ n₁ : ℕ, ∀ n, n₁ ≤ n → ∀ a b,
        B ≤ ∫ ω, |√(n : ℝ) *
          exZ (studentLaw 5) 5 (1 / 20) (arrY (fun n => n)) n ω a b| ^ k
            ∂(arrMu (studentLaw 5) (fun n => n) n) := by
  obtain ⟨c, C, H⟩ := student_heavy (by norm_num : (4 : ℝ) < 5)
  let := H.prob
  have hY : ∀ n, IidArray (arrMu (studentLaw 5) (fun n => n) n)
      (arrY (fun n => n) n) (studentLaw 5) :=
    fun n => iidArray_arr (studentLaw 5) (fun n => n) n
  obtain ⟨n₀, he, hD⟩ := ex_modelSeq H (by norm_num : (0 : ℝ) < 1 / 20)
    (by norm_num : (1 / 20 : ℝ) < 1 / 2 - 2 / 5) hY
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    aspect_sq_low aspect_sq_up
  refine ⟨n₀, hD, he, ?_, ?_⟩
  · have hl := H.lower 1 le_rfl
    rw [Real.one_rpow, mul_one] at hl
    exact H.c_pos.trans_le hl
  · intro k hk B
    exact ex_moments H (by norm_num) hY hk B

end AnisotropicLocalLaws
