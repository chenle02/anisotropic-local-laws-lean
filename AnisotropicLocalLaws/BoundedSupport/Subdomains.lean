import AnisotropicLocalLaws.BoundedSupport.Induction

/-! # Averaged error scales on spectral subdomains

`PsiAv` defines the averaged error scale using distance to support endpoints.
`cor_av` converts a stability-based bound to this common scale.
`Model.cor_truncated_edge` combines it with an anisotropic estimate near an edge.
-/


open MeasureTheory Filter Finset
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

/-! ### The common averaged error -/

/-- `χ²/(g + χ)` is nonincreasing in `g ≥ 0`. -/
theorem sq_div_le_of_le {χ g g' : ℝ} (hχ : 0 ≤ χ) (hg' : 0 ≤ g') (hgg : g' ≤ g) :
    χ ^ 2 / (g + χ) ≤ χ ^ 2 / (g' + χ) := by
  rcases (add_nonneg hg' hχ).lt_or_eq with h | h
  · exact div_le_div_of_nonneg_left (sq_nonneg _) h (by linarith)
  · have : χ = 0 := by linarith
    subst this; simp

/-- A bounded distance-plus-height scale compares the constant stability denominator
with the square-root stability denominator. -/
theorem sq_div_one_le {χ s C : ℝ} (hχ : 0 ≤ χ) (hsC : s ≤ C) :
    χ ^ 2 / (1 + χ) ≤ max 1 √C * (χ ^ 2 / (√s + χ)) := by
  set M := max 1 √C
  have hM : 1 ≤ M := le_max_left _ _
  have hsM : √s ≤ M := (Real.sqrt_le_sqrt hsC).trans (le_max_right _ _)
  rcases (add_nonneg (Real.sqrt_nonneg s) hχ).lt_or_eq with h | h
  · rw [mul_div_assoc', div_le_div_iff₀ (by linarith) h]
    have h1 : √s + χ ≤ M * (1 + χ) := by nlinarith
    nlinarith [sq_nonneg χ]
  · have h0 : χ = 0 := by linarith [Real.sqrt_nonneg s]
    subst h0; simp

section Av
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {U : ℕ → Type*}

/-- The averaged scale `χ^2/(√(κE + η) + χ) + 1/(n*η)`. -/
noncomputable def PsiAv (z : ∀ n, U n → ℂ) (κE : ∀ n, U n → ℝ) (χ : ℕ → ℝ) (n : ℕ) (u : U n) : ℝ :=
  χ n ^ 2 / (√(κE n u + (z n u).im) + χ n) + ((n : ℝ) * (z n u).im)⁻¹

/-- A stability-based averaged bound implies the `PsiAv` bound if the stability scale
dominates the square-root distance scale, or is one and distance plus height is bounded. -/
theorem cor_av {Λ : ∀ n, U n → Ω n → ℝ} (z : ∀ n, U n → ℂ) (κE g : ∀ n, U n → ℝ) (χ : ℕ → ℝ)
    {C : ℝ} (hχ0 : ∀ n, 0 ≤ χ n)
    (hη : ∀ n u, 0 < (z n u).im)
    (hcase : ∀ n u, √(κE n u + (z n u).im) ≤ g n u ∨
      (g n u = 1 ∧ κE n u + (z n u).im ≤ C))
    (h : SDom μ Λ (fun n u _ => χ n ^ 2 / (g n u + χ n) + ((n : ℝ) * (z n u).im)⁻¹)) :
    SDom μ Λ (fun n u _ => PsiAv z κE χ n u) := by
  refine SDom.of_const_mul (max 1 √C) (fun n u _ => ?_) (h.mono_right fun n u _ => ?_)
  · unfold PsiAv
    have : 0 ≤ ((n : ℝ) * (z n u).im)⁻¹ := by
      rcases (Nat.cast_nonneg n : (0 : ℝ) ≤ n).lt_or_eq with h0 | h0
      · exact (inv_pos.mpr (mul_pos h0 (hη n u))).le
      · rw [← h0]; simp
    have : 0 ≤ χ n ^ 2 / (√(κE n u + (z n u).im) + χ n) :=
      div_nonneg (sq_nonneg _) (add_nonneg (Real.sqrt_nonneg _) (hχ0 n))
    linarith
  · unfold PsiAv
    have hM : 1 ≤ max 1 √C := le_max_left _ _
    have hx : 0 ≤ ((n : ℝ) * (z n u).im)⁻¹ := by
      rcases (Nat.cast_nonneg n : (0 : ℝ) ≤ n).lt_or_eq with h0 | h0
      · exact (inv_pos.mpr (mul_pos h0 (hη n u))).le
      · rw [← h0]; simp
    have hA : χ n ^ 2 / (g n u + χ n) ≤ max 1 √C * (χ n ^ 2 /
        (√(κE n u + (z n u).im) + χ n)) := by
      have h0 : 0 ≤ χ n ^ 2 / (√(κE n u + (z n u).im) + χ n) :=
        div_nonneg (sq_nonneg _) (add_nonneg (Real.sqrt_nonneg _) (hχ0 n))
      rcases hcase n u with hc | ⟨hg1, hc⟩
      · exact (sq_div_le_of_le (hχ0 n) (Real.sqrt_nonneg _) hc).trans (le_mul_of_one_le_left h0 hM)
      · rw [hg1]; exact sq_div_one_le (hχ0 n) hc
    nlinarith

end Av


/-! ### Control-parameter comparison -/

/-- Two-sided bounds on the scalar imaginary part give corresponding two-sided
bounds on the control parameter by monotonicity of the square root. -/
theorem Psi_two_sided {U : ℕ → Type*} (z : ∀ n, U n → ℂ) (im_m : ∀ n, U n → ℝ) {n : ℕ} (u : U n)
    {c C X : ℝ} (hn : 0 < (n : ℝ)) (hη : 0 < (z n u).im) (hc : 0 ≤ c) (hC : 0 ≤ C)
    (hlo : c * X ≤ im_m n u) (hhi : im_m n u ≤ C * X) :
    √c * √(X / ((n : ℝ) * (z n u).im)) + ((n : ℝ) * (z n u).im)⁻¹ ≤ PsiT z im_m n u ∧
      PsiT z im_m n u ≤ √C * √(X / ((n : ℝ) * (z n u).im)) + ((n : ℝ) * (z n u).im)⁻¹ := by
  have hnη : 0 < (n : ℝ) * (z n u).im := mul_pos hn hη
  have e : (n : ℝ)⁻¹ * (im_m n u / (z n u).im) = im_m n u / ((n : ℝ) * (z n u).im) := by
    field_simp
  unfold PsiT
  rw [e]
  have h1 : c * X / ((n : ℝ) * (z n u).im) ≤ im_m n u / ((n : ℝ) * (z n u).im) :=
    div_le_div_of_nonneg_right hlo hnη.le
  have h2 : im_m n u / ((n : ℝ) * (z n u).im) ≤ C * X / ((n : ℝ) * (z n u).im) :=
    div_le_div_of_nonneg_right hhi hnη.le
  have eC : ∀ D : ℝ, 0 ≤ D → √(D * X / ((n : ℝ) * (z n u).im)) =
      √D * √(X / ((n : ℝ) * (z n u).im)) := by
    intro D hD
    rw [mul_div_assoc, Real.sqrt_mul hD]
  constructor
  · rw [← eC c hc]; linarith [Real.sqrt_le_sqrt h1]
  · rw [← eC C hC]; linarith [Real.sqrt_le_sqrt h2]


/-! ### Consequences for resolvent errors -/

section Cor
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {U : ℕ → Type*} {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {z : ∀ n, U n → ℂ} {φ : ∀ n, U n → ℝ} {K : ℝ}

/-- The scalar imaginary-part upper bound and the stated stability-scale comparison
convert local-law bounds into the common averaged scale and an explicit anisotropic scale. -/
theorem Model.cor_truncated {χ : ℕ → ℝ} (H : Model μ p B A Z z φ K) (κE g X : ∀ n, U n → ℝ)
    {C Cav : ℝ} (hC : 0 ≤ C) (hχ0 : ∀ n, 0 ≤ χ n)
    (hmX : ∀ n u, (mdet (B n) (A n) (z n u)).im ≤ C * X n u)
    (hcase : ∀ n u, √(κE n u + (z n u).im) ≤ g n u ∨
      (g n u = 1 ∧ κE n u + (z n u).im ≤ Cav))
    (hΛ : SDom μ (fun n u ω => ‖mn (B n) (A n) (z n u) (Z n ω) - mdet (B n) (A n) (z n u)‖)
      (fun n u _ => χ n ^ 2 / (g n u + χ n) + ((n : ℝ) * (z n u).im)⁻¹))
    (hJ : ODomMat μ (fun n u ω => Jmat (B n) (A n) (z n u) (Z n ω) -
        Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u)))
      (fun n u _ => χ n + PsiT z (fun n u => (mdet (B n) (A n) (z n u)).im) n u)) :
    SDom μ (fun n u ω => ‖mn (B n) (A n) (z n u) (Z n ω) - mdet (B n) (A n) (z n u)‖)
        (fun n u _ => PsiAv z κE χ n u) ∧
      ODomMat μ (fun n u ω => Jmat (B n) (A n) (z n u) (Z n ω) -
          Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u)))
        (fun n u _ => χ n + (√C * √(X n u / ((n : ℝ) * (z n u).im)) +
          ((n : ℝ) * (z n u).im)⁻¹)) := by
  have S := H.standing (μ := μ)
  refine ⟨cor_av z κE g χ hχ0 H.im_z hcase hΛ, hJ.mono_right fun n w ω => ?_⟩
  have hn : (0 : ℝ) < n := by exact_mod_cast H.pos n w.1
  have hb := (Psi_two_sided z (fun n u => (mdet (B n) (A n) (z n u)).im) w.1 hn (H.im_z n w.1)
    le_rfl hC (by simpa using (S.im_m_pos n w.1).le) (hmX n w.1)).2
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- A square-root stability scale with `κE ≤ κ` gives the common averaged bound
and the anisotropic scale determined by the scalar imaginary-part upper bound. -/
theorem Model.cor_truncated_edge {χ : ℕ → ℝ} (H : Model μ p B A Z z φ K)
    (κ κE X : ∀ n, U n → ℝ) {C : ℝ} (hC : 0 ≤ C) (hχ0 : ∀ n, 0 ≤ χ n)
    (hκE : ∀ n u, κE n u ≤ κ n u)
    (hmX : ∀ n u, (mdet (B n) (A n) (z n u)).im ≤ C * X n u)
    (hΛ : SDom μ (fun n u ω => ‖mn (B n) (A n) (z n u) (Z n ω) - mdet (B n) (A n) (z n u)‖)
      (fun n u _ => χ n ^ 2 / (√(κ n u + (z n u).im) + χ n) + ((n : ℝ) * (z n u).im)⁻¹))
    (hJ : ODomMat μ (fun n u ω => Jmat (B n) (A n) (z n u) (Z n ω) -
        Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u)))
      (fun n u _ => χ n + PsiT z (fun n u => (mdet (B n) (A n) (z n u)).im) n u)) :
    SDom μ (fun n u ω => ‖mn (B n) (A n) (z n u) (Z n ω) - mdet (B n) (A n) (z n u)‖)
        (fun n u _ => PsiAv z κE χ n u) ∧
      ODomMat μ (fun n u ω => Jmat (B n) (A n) (z n u) (Z n ω) -
          Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u)))
        (fun n u _ => χ n + (√C * √(X n u / ((n : ℝ) * (z n u).im)) +
          ((n : ℝ) * (z n u).im)⁻¹)) :=
  H.cor_truncated κE (fun n u => √(κ n u + (z n u).im)) X (Cav := 0) hC hχ0 hmX
    (fun n u => Or.inl (Real.sqrt_le_sqrt (by linarith [hκE n u]))) hΛ hJ

end Cor

end AnisotropicLocalLaws
