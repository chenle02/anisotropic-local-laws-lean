import AnisotropicLocalLaws.Dyson.LipschitzTransform

/-! # Bounds for scalar solutions in a local-law model

`Model.hpert_of_le` bounds deterministic resolvents for nearby scalar arguments.
`Model.hmY_sq` bounds m, and `Model.hmlip_K` controls its spectral increments.
`Model.hmκ_top` compares |m|² with Im m at heights at least one.
-/

open MeasureTheory Filter
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {U : ℕ → Type*} {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {z : ∀ n, U n → ℂ} {φ : ∀ n, U n → ℝ} {K : ℝ}

/-- The model assumptions bound the aspect ratio by K. -/
theorem Model.aspect_div_le (H : Model μ p B A Z z φ K) {n : ℕ} (w : U n) :
    (Fintype.card (Fin (p n)) : ℝ) / Fintype.card (Fin n) ≤ K := by
  have hn : (0 : ℝ) < n := by exact_mod_cast H.pos n w
  rw [Fintype.card_fin, Fintype.card_fin, div_le_iff₀ hn]
  exact H.aspect n

/-- If the scalar perturbation radius is at most `1 / (4K⁵)`, then both deterministic
resolvent norms at a nearby upper half-plane argument are at most `2K`. -/
theorem Model.hpert_of_le (H : Model μ p B A Z z φ K) {lam1 : ℝ} (hlam : lam1 ≤ 1 / (4 * K ^ 5)) :
    ∀ n w (v : ℂ), 0 < v.im → ‖v - mdet (B n) (A n) (z n w)‖ ≤ lam1 →
      ‖Mof (B n) (z n w) (phi (A n) v)‖ ≤ 2 * K ∧ ‖Rof (A n) v‖ ≤ 2 * K := by
  intro n w v _ hv
  have hK := H.one_le
  have hs := (H.detBounds n w).solves
  obtain ⟨_, _⟩ := H.nonempty w
  have h5 : 4 * K ^ 5 * ‖v - mdet (B n) (A n) (z n w)‖ ≤ 1 := by
    have := hv.trans hlam
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  have h2 : 2 * K * K * ‖v - mdet (B n) (A n) (z n w)‖ ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) h5
    have : K ^ 2 ≤ K ^ 5 := pow_le_pow_right₀ hK (by norm_num)
    nlinarith
  obtain ⟨-, -, k3, k4, -⟩ := perturbation_core (isUnit_one_add_smul (H.symm_A n) hs.1)
    (isUnit_Mof_of_im (H.symm_B n) (H.symm_A n) (H.im_z n w) hs.1) (H.norm_A n) (H.norm_R n w)
    (H.norm_M n w) h2 (by rw [show 4 * K ^ 3 * K ^ 2 = 4 * K ^ 5 by ring]; exact h5)
  exact ⟨k4, k3⟩

/-- The model assumptions give `|m| ≤ K²`. -/
theorem Model.hmY_sq (H : Model μ p B A Z z φ K) :
    ∀ n w, ‖mdet (B n) (A n) (z n w)‖ ≤ K ^ 2 := by
  intro n w
  obtain ⟨_, _⟩ := H.nonempty w
  exact (H.detBounds n w).norm_m

/-- The scalar solution has increments bounded by K times the parameter distance
and the product of inverse imaginary parts. -/
theorem Model.hmlip_K (H : Model μ p B A Z z φ K) :
    ∀ n w w', ‖mdet (B n) (A n) (z n w) - mdet (B n) (A n) (z n w')‖ ≤
      K * (‖z n w - z n w'‖ * ((z n w).im⁻¹ * (z n w').im⁻¹)) := by
  intro n w w'
  obtain ⟨_, _⟩ := H.nonempty w
  have h1 := (H.im_z n w).le
  have h2 := (H.im_z n w').le
  exact (mdet_lip (H.symm_B n) (H.symm_A n) (H.im_z n w) (H.im_z n w')).trans
    (mul_le_mul_of_nonneg_right (H.aspect_div_le w) (by positivity))

/-- `κ_m |m|² ≤ Im m` at one point, with `κ_m = ω/K`, from `Im h ≥ ω` at that point. -/
theorem Model.mκ_point (H : Model μ p B A Z z φ K) {n : ℕ} (w : U n) {ω : ℝ}
    (hω : ω ≤ (z n w - phi (A n) (mdet (B n) (A n) (z n w))).im) :
    ω / K * ‖mdet (B n) (A n) (z n w)‖ ^ 2 ≤ (mdet (B n) (A n) (z n w)).im := by
  have hK : 0 < K := by linarith [H.one_le]
  obtain ⟨_, _⟩ := H.nonempty w
  have hm := (H.detBounds n w).solves.1
  have h1 := im_h_mul_norm_sq_le (H.symm_B n) (H.symm_A n) (H.im_z n w)
  have h2 := mul_le_mul_of_nonneg_right hω (sq_nonneg ‖mdet (B n) (A n) (z n w)‖)
  have h3 := mul_le_mul_of_nonneg_right (H.aspect_div_le w) hm.le
  rw [div_mul_eq_mul_div, div_le_iff₀ hK]
  linarith

/-- At spectral heights at least one, `|m|² / K ≤ Im m`. -/
theorem Model.hmκ_top (H : Model μ p B A Z z φ K) :
    ∀ n w, 1 ≤ (z n w).im →
      1 / K * ‖mdet (B n) (A n) (z n w)‖ ^ 2 ≤ (mdet (B n) (A n) (z n w)).im := by
  intro n w h1
  obtain ⟨_, _⟩ := H.nonempty w
  exact H.mκ_point w (h1.trans (im_h_ge (H.symm_B n) (H.symm_A n) (H.im_z n w)))

end AnisotropicLocalLaws
