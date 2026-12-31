import AnisotropicLocalLaws.Examples.FixedLaw
import AnisotropicLocalLaws.Examples.HeavyMatrix

/-! # Model sequences from truncated heavy-tailed entries

`modelSeq_of_c1_c4` supplies a model sequence with identity population and zero deformation.
`ex_modelSeq` constructs such a sequence from independent heavy-tailed entries,
using a modified cutoff at finitely many sizes.
`arrMu` defines the product law, and `iidArray_arr` identifies its independent coordinates.
-/

open MeasureTheory Filter Finset ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

/-- Independent centered entries with normalized variance, a fourth-moment
bound, the stated aspect bounds, and stochastic support give a model sequence
with identity population and zero deformation. -/
theorem modelSeq_of_c1_c4 {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    {p : ℕ → ℕ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ} {χ : ℕ → ℝ} {τ₀ C4 cχ : ℝ}
    (h0 : 0 < τ₀) (h1 : τ₀ < 1) (hC : 0 < C4) (hc1 : ∀ n, IidEntries (μ n) n (p n) (Z n) C4)
    (hlow : ∀ n : ℕ, τ₀ * n ≤ p n) (hup : ∀ n : ℕ, (p n : ℝ) ≤ τ₀⁻¹ * n)
    (hc4 : EntryTailControl μ p Z χ cχ) :
    ModelSeq μ p (fun _ => 0) (fun _ => 1) Z χ τ₀ C4 cχ := by
  have hT : 1 ≤ τ₀⁻¹ := (one_le_inv₀ h0).mpr h1.le
  have e1 : ∀ n : ℕ, cx (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := fun n =>
    Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one
  have e0 : ∀ n : ℕ, cx (0 : Matrix (Fin (p n)) (Fin (p n)) ℝ) = 0 := fun n =>
    Matrix.map_zero _ Complex.ofReal_zero
  refine ⟨h0, h1, hC, fun _ => Matrix.transpose_zero, fun _ => Matrix.transpose_one, hc1,
    fun n hn => ?_, fun n => ?_, fun n => ?_, hlow, hup, hc4⟩
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [e1, norm_one]; exact h1.le
  · rw [e1]; exact matrix_identity_norm_le_one.trans hT
  · rw [e0, norm_zero]; linarith

theorem aspect_sq_low (n : ℕ) : (1 / 2 : ℝ) * n ≤ (n : ℝ) := by
  linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

theorem aspect_sq_up (n : ℕ) : (n : ℝ) ≤ (1 / 2 : ℝ)⁻¹ * n := by
  have e : ((1 : ℝ) / 2)⁻¹ = 2 := by norm_num
  rw [e]
  linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-! ### Truncated heavy tails -/

/-- Independent copies of a heavy-tailed law, truncated with
`0 < δ < 1/2 - 2/ν`, give a model sequence under the stated aspect bounds.
A cutoff indexed by `max(n, n₀)` supplies the entry conditions at every size. -/
theorem ex_modelSeq {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    {p : ℕ → ℕ} {Y : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ} {ρ : Measure ℝ}
    {ν c C δ τ₀ : ℝ} (H : HeavyLaw ρ ν c C) (hδ : 0 < δ) (hδ' : δ < 1 / 2 - 2 / ν)
    (hY : ∀ n, IidArray (μ n) (Y n) ρ) (h0 : 0 < τ₀) (h1 : τ₀ < 1)
    (hlow : ∀ n : ℕ, τ₀ * n ≤ p n) (hup : ∀ n : ℕ, (p n : ℝ) ≤ τ₀⁻¹ * n) :
    ∃ n₀ : ℕ, (∀ n, n₀ ≤ n → exZm ρ ν δ n₀ Y n = exZ ρ ν δ Y n) ∧
      ModelSeq μ p (fun _ => 0) (fun _ => 1) (exZm ρ ν δ n₀ Y)
        (fun n => (n : ℝ) ^ (-(1 / 2 : ℝ) + 2 / ν + δ)) τ₀ (exC4 ρ) (1 / 2 - 2 / ν - δ) := by
  obtain ⟨n₀, he, hc1, hc4⟩ := ex_all_n H hδ hδ' hY
  exact ⟨n₀, he, modelSeq_of_c1_c4 h0 h1 H.exC4_pos hc1 hlow hup hc4⟩

/-- The product law of an `n × p(n)` array of independent copies of `y ∼ ρ`. -/
noncomputable def arrMu (ρ : Measure ℝ) (p : ℕ → ℕ) (n : ℕ) : Measure (ArrΩ p n) :=
  Measure.pi fun _ => ρ

theorem iidArray_arr (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (p : ℕ → ℕ) (n : ℕ) :
    IidArray (arrMu ρ p n) (arrY p n) ρ :=
  iidArray_pi p n ρ





end AnisotropicLocalLaws
