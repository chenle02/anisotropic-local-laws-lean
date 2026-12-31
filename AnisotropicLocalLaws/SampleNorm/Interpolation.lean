import AnisotropicLocalLaws.Truncation.Matrix

/-! # Norm bounds for lexicographic interpolation

`interpM` takes entries from one matrix before a selected position and from another afterward.
`norm_diag_ind_le` bounds diagonal coordinate masks.
`norm_interp_le` bounds the interpolated norm by twice the sum of the two original norms.
This deterministic estimate accompanies Ding–Yang sample norm bounds.
-/

open MeasureTheory Filter Finset ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator BigOperators Topology

namespace AnisotropicLocalLaws

/-! ### Lexicographic interpolation -/

section Interp
variable {n p : ℕ}

/-- The entries of `Z₁` at the pairs before `(i₀, j₀)` in lexicographic order, those of `Z₂` at the
other pairs. -/
def interpM (Z₁ Z₂ : Matrix (Fin n) (Fin p) ℝ) (i₀ : Fin n) (j₀ : Fin p) :
    Matrix (Fin n) (Fin p) ℝ :=
  Matrix.of fun a b => if a < i₀ ∨ (a = i₀ ∧ b < j₀) then Z₁ a b else Z₂ a b

theorem norm_diag_ind_le {m : ℕ} (s : Fin m → Prop) [DecidablePred s] :
    ‖(Matrix.diagonal fun a => if s a then (1 : ℂ) else 0 : Matrix (Fin m) (Fin m) ℂ)‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  intro a
  split_ifs <;> simp

/-- Lexicographic interpolation satisfies `‖Z‖ ≤ 2‖Z₁‖ + 2‖Z₂‖`
for arbitrary real matrices of the same size. -/
theorem norm_interp_le (Z₁ Z₂ : Matrix (Fin n) (Fin p) ℝ) (i₀ : Fin n) (j₀ : Fin p) :
    ‖(interpM Z₁ Z₂ i₀ j₀).map Complex.ofReal‖ ≤
      2 * ‖Z₁.map Complex.ofReal‖ + 2 * ‖Z₂.map Complex.ofReal‖ := by
  set M₁ := Z₁.map Complex.ofReal
  set M₂ := Z₂.map Complex.ofReal
  let d (s : Fin n → Prop) [DecidablePred s] : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.diagonal fun a => if s a then (1 : ℂ) else 0
  let f (s : Fin p → Prop) [DecidablePred s] : Matrix (Fin p) (Fin p) ℂ :=
    Matrix.diagonal fun a => if s a then (1 : ℂ) else 0
  have e : (interpM Z₁ Z₂ i₀ j₀).map Complex.ofReal =
      d (· < i₀) * M₁ + d (i₀ < ·) * M₂ +
        (d (· = i₀) * M₁ * f (· < j₀) + d (· = i₀) * M₂ * f (fun b => ¬ b < j₀)) := by
    ext a b
    simp only [d, f, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply,
      interpM, Matrix.of_apply, M₁, M₂]
    rcases lt_trichotomy a i₀ with h | h | h
    · simp [h, h.ne, h.not_gt]
    · subst h
      by_cases hb : b < j₀ <;> simp [hb]
    · simp [h, h.ne', h.not_gt]
  have h1 : ∀ (s : Fin n → Prop) [DecidablePred s] (M : Matrix (Fin n) (Fin p) ℂ),
      ‖d s * M‖ ≤ ‖M‖ := fun s _ M => (Matrix.l2_opNorm_mul _ _).trans
    ((mul_le_mul_of_nonneg_right (norm_diag_ind_le s) (norm_nonneg _)).trans (one_mul _).le)
  have h2 : ∀ (s : Fin p → Prop) [DecidablePred s] (M : Matrix (Fin n) (Fin p) ℂ),
      ‖M * f s‖ ≤ ‖M‖ := fun s _ M => (Matrix.l2_opNorm_mul _ _).trans
    ((mul_le_mul_of_nonneg_left (norm_diag_ind_le s) (norm_nonneg _)).trans (mul_one _).le)
  rw [e]
  have k1 := h1 (· < i₀) M₁
  have k2 := h1 (i₀ < ·) M₂
  have k3 := (h2 (· < j₀) (d (· = i₀) * M₁)).trans (h1 (· = i₀) M₁)
  have k4 := (h2 (fun b => ¬ b < j₀) (d (· = i₀) * M₂)).trans (h1 (· = i₀) M₂)
  have t1 := norm_add_le (d (· < i₀) * M₁ + d (i₀ < ·) * M₂)
    (d (· = i₀) * M₁ * f (· < j₀) + d (· = i₀) * M₂ * f (fun b => ¬ b < j₀))
  have t2 := norm_add_le (d (· < i₀) * M₁) (d (i₀ < ·) * M₂)
  have t3 := norm_add_le (d (· = i₀) * M₁ * f (· < j₀)) (d (· = i₀) * M₂ * f (fun b => ¬ b < j₀))
  linarith

end Interp







end AnisotropicLocalLaws
