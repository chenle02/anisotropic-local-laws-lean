import AnisotropicLocalLaws.Eigenvalues.OutsideImaginaryPart

/-! # Uniform bounds on the empirical spectrum

`spectrum_bounded_whp` bounds all eigenvalues in absolute value by τ⁻¹.
Its hypotheses are deterministic matrix norm bounds, a high probability norm bound
for an approximating sample and a small difference between the two samples.
-/

open MeasureTheory Filter Finset
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ} {A : ∀ n, Matrix (Fin n) (Fin n) ℝ}
  {atoms : ℕ → Finset ℝ} {ι : ℕ → Type*} {l u : ∀ n, ι n → ℝ} {τ₀ τ τA cA ε Cm CZ : ℝ}

/-- If `τ₀⁻¹ + τ₀⁻¹(CZ + 1)² ≤ τ⁻¹`, deterministic matrix bounds and a close sample
with norm at most CZ imply `|λ| ≤ τ⁻¹` for every eigenvalue with high probability. -/
theorem spectrum_bounded_whp (Z Zt : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ) (h0 : 0 < τ₀)
    (hτC : τ₀⁻¹ + τ₀⁻¹ * (CZ + 1) ^ 2 ≤ τ⁻¹) (hnA : ∀ n, ‖cx (A n)‖ ≤ τ₀⁻¹)
    (hnB : ∀ n, ‖cx (B n)‖ ≤ τ₀⁻¹)
    (hclose : WHP μ fun n => {ω | ‖cx (Z n ω - Zt n ω)‖ ≤ (n : ℝ) ^ (-2 : ℝ)})
    (hnorm : WHP μ fun n => {ω | ‖cx (Zt n ω)‖ ≤ CZ}) :
    WHP μ fun n => {ω | ∀ x ∈ spectrum ℝ ((Z n ω)ᵀ * A n * Z n ω + B n), |x| ≤ τ⁻¹} := by
  intro D hD
  filter_upwards [(hclose.inter hnorm) D hD, eventually_one_le_natCast] with n hn hn1
  refine (measureReal_mono (Set.compl_subset_compl.mpr ?_)).trans hn
  rintro ω ⟨h2, h3⟩ x hx
  have h2' : ‖cx (Z n ω - Zt n ω)‖ ≤ (n : ℝ) ^ (-2 : ℝ) := h2
  have h3' : ‖cx (Zt n ω)‖ ≤ CZ := h3
  have h4 : ‖cx (Z n ω)‖ ≤ CZ + 1 := by
    have e : cx (Z n ω) = cx (Zt n ω) + cx (Z n ω - Zt n ω) := by ext i j; simp
    have h5 : (n : ℝ) ^ (-2 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add h3' (h2'.trans h5))
  refine ((abs_le_norm_of_mem_spectrum hx).trans (norm_hmat_le _ _ _)).trans (le_trans ?_ hτC)
  have := hnB n
  have := hnA n
  gcongr

end AnisotropicLocalLaws
