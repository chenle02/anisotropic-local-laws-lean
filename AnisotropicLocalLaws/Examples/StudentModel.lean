import AnisotropicLocalLaws.Examples.HeavyInstance
import AnisotropicLocalLaws.Examples.StudentDensity
import AnisotropicLocalLaws.Examples.StudentScale

/-! # Random matrix models with Student entries

`student_heavy` gives a symmetric variance-one Student law with two-sided polynomial tails.
`student_c1_c4` gives eventual entry conditions and stochastic support for its truncations.
`student_modelSeq` constructs a model sequence with identity population and zero deformation
under the stated aspect bounds, after changing finitely many cutoffs.
-/

open MeasureTheory Filter Set
open scoped Matrix

namespace AnisotropicLocalLaws

/-- For `ν > 4`, the rescaled Student law is a symmetric probability law
with second moment one and two-sided polynomial tail bounds of exponent `ν`. -/
theorem student_heavy {ν : ℝ} (hν : 4 < ν) :
    ∃ c C : ℝ, HeavyLaw (studentLaw ν) ν c C := by
  refine ⟨(studentLo ν / ν / studentMass ν) * (max (studentScale ν) 1) ^ (-ν),
    max (studentHi ν / ν / studentMass ν) 1 * (studentScale ν) ^ (-ν), ?_⟩
  exact {
    prob := studentLaw_prob hν
    symm := studentLaw_symm ν
    var := studentLaw_var hν
    nu := hν
    c_pos := mul_pos (div_pos (div_pos (studentLo_pos hν) (by linarith)) (studentMass_pos hν))
      (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) _)
    lower := fun _ hs => studentLaw_tail_lower hν hs
    upper := fun _ hs => studentLaw_tail_upper hν hs }

/-- For `ν > 4` and `0 < δ < 1/2 - 2/ν`, normalized truncations of independent
Student entries eventually satisfy the centering, variance, and fourth-moment
conditions and have stochastic support scale `n^(-1/2 + 2/ν + δ)`. -/
theorem student_c1_c4 {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} {p : ℕ → ℕ}
    {Y : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
    {ν δ : ℝ} (hν : 4 < ν) (hδ : 0 < δ) (hδ' : δ < 1 / 2 - 2 / ν)
    (hY : ∀ n, IidArray (μ n) (Y n) (studentLaw ν)) :
    (∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      IidEntries (μ n) n (p n) (exZ (studentLaw ν) ν δ Y n) (exC4 (studentLaw ν))) ∧
    EntryTailControl μ p (exZ (studentLaw ν) ν δ Y)
      (fun n => (n : ℝ) ^ (-(1 / 2 : ℝ) + 2 / ν + δ)) (1 / 2 - 2 / ν - δ) := by
  obtain ⟨c, C, H⟩ := student_heavy hν
  exact ⟨ex_c1 H hδ hY, ex_c4 H hδ hδ' μ Y⟩

/-- Under the stated aspect bounds, normalized Student truncations with
`0 < δ < 1/2 - 2/ν` give a model sequence with identity population and zero
deformation after modifying finitely many cutoffs. -/
theorem student_modelSeq {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} {p : ℕ → ℕ}
    {Y : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
    {ν δ τ₀ : ℝ} (hν : 4 < ν) (hδ : 0 < δ)
    (hδ' : δ < 1 / 2 - 2 / ν)
    (hY : ∀ n, IidArray (μ n) (Y n) (studentLaw ν))
    (h0 : 0 < τ₀) (h1 : τ₀ < 1)
    (hlow : ∀ n : ℕ, τ₀ * n ≤ p n)
    (hup : ∀ n : ℕ, (p n : ℝ) ≤ τ₀⁻¹ * n) :
    ∃ n₀ : ℕ,
      (∀ n, n₀ ≤ n → exZm (studentLaw ν) ν δ n₀ Y n =
        exZ (studentLaw ν) ν δ Y n) ∧
      ModelSeq μ p (fun _ => 0) (fun _ => 1)
        (exZm (studentLaw ν) ν δ n₀ Y)
        (fun n => (n : ℝ) ^ (-(1 / 2 : ℝ) + 2 / ν + δ))
        τ₀ (exC4 (studentLaw ν)) (1 / 2 - 2 / ν - δ) := by
  obtain ⟨c, C, H⟩ := student_heavy hν
  exact ex_modelSeq H hδ hδ' hY h0 h1 hlow hup

end AnisotropicLocalLaws
