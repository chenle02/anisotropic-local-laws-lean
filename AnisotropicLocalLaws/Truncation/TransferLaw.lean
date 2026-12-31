import AnisotropicLocalLaws.Truncation.BoundedLaw

/-! # Local-law transfer on a general spectral domain

`SuppEv.of_trunc` gives eventual bounded-entry assumptions for normalized truncations.
`OrigLaw` combines averaged scale χ²/(g + χ) + 1/(nη) and anisotropic scale χ + Ψ.
`law_transfer` obtains these laws for the original matrix from a bounded-entry law,
entry moment and tail control, and deterministic domain bounds.
-/

open MeasureTheory Filter Finset ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χ : ℕ → ℝ} {C4 cχ K : ℝ} {g : ℕ → ℂ → ℝ} {N : ℕ} {S : ℕ → Set ℂ}

/-- For `0 < ε < cχ/2`, the truncation satisfies eventual bounded-entry assumptions
with level `3n^ε χ`, fourth moment constant 16 C4, and tail exponent cχ/2. -/
theorem SuppEv.of_trunc (H : ∀ n, IidEntries (μ n) n (p n) (Z n) C4) (S : EntryTailControl μ p Z χ cχ)
    (hC4 : 0 ≤ C4) {ε : ℝ} (hε : 0 < ε) (hε2 : ε < cχ / 2) :
    SuppEv μ p (truncZ μ Z χ ε) (fun n => 3 * (n : ℝ) ^ ε * χ n) (16 * C4) (cχ / 2) := by
  refine ⟨by linarith, by linarith [S.c_pos],
    fun n a b => truncE_measurable ((H n).entry a b).meas, ?_⟩
  filter_upwards [as_support_i H S hε hε2] with n h
  simpa only [mul_assoc] using h

/-- On S at sizes n ≥ N, the averaged error is dominated by
`χ²/(g + χ) + 1/(nη)` and the anisotropic error by χ + Ψ. -/
def OrigLaw (μ : ∀ n, Measure (Ω n)) (p : ℕ → ℕ) (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (A : ∀ n, Matrix (Fin n) (Fin n) ℝ) (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ)
    (χ : ℕ → ℝ) (g : ℕ → ℂ → ℝ) (N : ℕ) (S : ℕ → Set ℂ) : Prop :=
  SDom μ (fun n (u : DomLab N S n) ω => ‖mn (B n) (A n) u.1 (Z n ω) - mdet (B n) (A n) u.1‖)
      (fun n u _ => χ n ^ 2 / (g n u.1 + χ n) + ((n : ℝ) * u.1.im)⁻¹) ∧
    ODomMat μ (fun n (u : DomLab N S n) ω => Jmat (B n) (A n) u.1 (Z n ω) -
        Pimat (B n) (A n) u.1 (mdet (B n) (A n) u.1))
      (fun n u _ => χ n + PsiT (fun n (u : DomLab N S n) => u.1)
        (fun n u => (mdet (B n) (A n) u.1).im) n u)

/-- `√1 √(m/(nη)) + 1/(nη) = Ψ`. -/
theorem psi_form {U : ℕ → Type*} (z : ∀ n, U n → ℂ) (im_m : ∀ n, U n → ℝ) (n : ℕ) (u : U n) :
    √(1 : ℝ) * √(im_m n u / ((n : ℝ) * (z n u).im)) + ((n : ℝ) * (z n u).im)⁻¹ =
      PsiT z im_m n u := by
  rw [PsiT, Real.sqrt_one, one_mul]
  congr 2
  rw [div_mul_eq_div_div, inv_mul_eq_div, div_right_comm]

/-- Entry moments and tails, deterministic bounds, height at least 1/n, and a
bounded-entry law on S give the averaged and anisotropic laws for the original matrix. -/
theorem law_transfer (D : ModelDet p B A (fun n (u : DomLab N S n) => u.1) K)
    (H : ∀ n, IidEntries (μ n) n (p n) (Z n) C4) (C : EntryTailControl μ p Z χ cχ) (hC4 : 0 ≤ C4)
    (hη : ∀ (n : ℕ) (u : DomLab N S n), (n : ℝ)⁻¹ ≤ u.1.im)
    (hg : ∀ n (u : DomLab N S n), 0 ≤ g n u.1)
    (L : BddLaw.{u} p B A g N S) : OrigLaw μ p B A Z χ g N S := by
  have hL := fun ε (h1 : 0 < ε) (h2 : ε < cχ / 2) => L.domLaw (SuppEv.of_trunc H C hC4 h1 h2)
  have hs : ∀ n (u : DomLab N S n), √(g n u.1 ^ 2 - u.1.im + u.1.im) = g n u.1 := fun n u => by
    rw [sub_add_cancel, Real.sqrt_sq (hg n u)]
  obtain ⟨h1, h2⟩ := edge_of_trunc D H C (fun n u => g n u.1 ^ 2 - u.1.im)
    (fun n u => g n u.1 ^ 2 - u.1.im) (fun n u => (mdet (B n) (A n) u.1).im) zero_le_one
    (fun _ _ => le_rfl) (fun _ _ => (one_mul _).ge) hη
    (fun ε e1 e2 => by simpa only [hs] using (hL ε e1 e2).2.1) (fun ε e1 e2 => (hL ε e1 e2).2.2)
  refine ⟨by simpa only [PsiAv, hs] using h1, ?_⟩
  simpa only [psi_form (fun n (u : DomLab N S n) => u.1)
    (fun n u => (mdet (B n) (A n) u.1).im)] using h2

end AnisotropicLocalLaws
