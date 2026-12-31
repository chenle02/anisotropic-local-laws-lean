import AnisotropicLocalLaws.CovarianceEdge.ReciprocalDomain

/-! # Population and aspect bounds

`ky_eig_abs_le` bounds population eigenvalues by the operator norm.
`ky_population_bounds` bounds the scaled eigenvalues of a positive semidefinite population.
`ky_reverse_aspect` bounds the reciprocal aspect ratio, and `ky_regular_gaps`
extracts separation from zero and the population poles at a regular edge.
-/

open Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators Topology

namespace AnisotropicLocalLaws

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}

theorem ky_eig_nonneg (hA : Aᵀ = A) (hP : A.PosSemidef) (i : Fin (Fintype.card n)) :
    0 ≤ eigList hA i := by
  have hAh := real_symmetric_matrix_hermitian A hA
  have hs : eigList hA i ∈ spectrum ℝ A := by
    rw [spectrum_eq_range_cx hAh, eigList_eq hA hAh]
    exact Set.mem_range_self _
  rw [hP.isHermitian.spectrum_real_eq_range_eigenvalues] at hs
  obtain ⟨j, hj⟩ := hs
  rw [← hj]
  exact hP.eigenvalues_nonneg j

theorem ky_eig_abs_le (hA : Aᵀ = A) (i : Fin (Fintype.card n)) :
    |eigList hA i| ≤ ‖A‖ := by
  have hAh := real_symmetric_matrix_hermitian A hA
  rw [eigList_eq hA hAh, ← norm_cx]
  exact HermitianEigenvalueBound.herm_eig_le_norm _ hAh _

theorem ky_population_bounds {p : ℕ} {τ₀ : ℝ} (h0 : 0 < τ₀)
    (hA : Aᵀ = A) (hP : A.PosSemidef) (hnorm : ‖A‖ ≤ τ₀⁻¹)
    (hy : (p : ℝ) / Fintype.card n ≤ τ₀⁻¹) :
    ∀ i, 0 ≤ kyS p hA i ∧ |kyS p hA i| ≤ τ₀⁻¹ ^ 2 := by
  intro i
  have hy0 : 0 ≤ (p : ℝ) / Fintype.card n := by positivity
  refine ⟨mul_nonneg hy0 (ky_eig_nonneg hA hP i), ?_⟩
  rw [kyS, abs_mul, abs_of_nonneg hy0]
  calc
    _ ≤ τ₀⁻¹ * τ₀⁻¹ := mul_le_mul hy ((ky_eig_abs_le hA i).trans hnorm)
      (abs_nonneg _) (inv_pos.mpr h0).le
    _ = _ := (pow_two _).symm

omit [DecidableEq n] in
theorem ky_reverse_aspect {p : ℕ} {τ₀ : ℝ} (h0 : 0 < τ₀)
    (hy : τ₀ ≤ (p : ℝ) / Fintype.card n) :
    (Fintype.card n : ℝ) / p ≤ τ₀⁻¹ := by
  rw [← inv_div]
  exact inv_anti₀ h0 hy

omit [DecidableEq n] in
theorem ky_counts_positive {p : ℕ} {τ₀ : ℝ} (h0 : 0 < τ₀)
    (hy : τ₀ ≤ (p : ℝ) / Fintype.card n) : 0 < p ∧ Nonempty n := by
  have hp : (0 : ℝ) < (p : ℝ) / Fintype.card n := h0.trans_le hy
  constructor
  · by_contra hn
    have : p = 0 := by omega
    simp [this] at hp
  · by_contra hn
    rw [not_nonempty_iff] at hn
    simp at hp

theorem ky_regular_gaps {p : ℕ} (hp : 0 < p) (hA : Aᵀ = A) {τ e he : ℝ}
    (H : IsRegularEdge (0 : Matrix (Fin p) (Fin p) ℝ) A τ e he) :
    τ ≤ |he| ∧ ∀ i, τ ≤ |he - kyS p hA i| := by
  constructor
  · by_contra hc
    have ha := abs_lt.mp (lt_of_not_ge hc)
    have ht : (0 : ℝ) ∈ Set.Ioo (he - τ) (he + τ) := ⟨by linarith, by linarith⟩
    exact (ky_admissible hp hA (H.nhd ht)).1 rfl
  · intro i
    by_contra hc
    have ha := abs_lt.mp (lt_of_not_ge hc)
    have ht : kyS p hA i ∈ Set.Ioo (he - τ) (he + τ) := ⟨by linarith, by linarith⟩
    have hn := ((ky_mem_admD_iff hp hA _).mp (H.nhd ht)).2 i
    exact hn (sub_self _)

end AnisotropicLocalLaws
