import AnisotropicLocalLaws.CovarianceEdge.Calculus
import AnisotropicLocalLaws.Dyson.Endpoints

/-! # The reciprocal covariance domain

`ky_mem_admD_iff` characterizes admissibility by separation from zero and scaled eigenvalues.
`ky_xtilde_eq` identifies the matrix trace map with the reciprocal scalar map.
`ky_xtilde_hasDerivAt` and `ky_xtilde_deriv2` give its first and second derivatives.
-/

open Set Filter
open scoped Matrix Matrix.Norms.L2Operator BigOperators Topology

namespace AnisotropicLocalLaws

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}

theorem ky_det_of_eigen (hA : Aᵀ = A) {u : ℝ}
    (hd : ∀ i, 1 + u * eigList hA i ≠ 0) : (1 + u • A).det ≠ 0 := by
  by_cases hu : u = 0
  · simp [hu]
  have hAh := real_symmetric_matrix_hermitian A hA
  have hn : -u⁻¹ ∉ spectrum ℝ A := by
    intro hn
    obtain ⟨j, hj⟩ := (mem_spectrum_iff_eig hAh _).mp hn
    let i := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm j
    have hi : eigList hA i = -u⁻¹ := by
      rw [eigList_eq hA hAh]
      simpa only [i, Equiv.apply_symm_apply] using hj
    apply hd i
    rw [hi]
    field_simp
    ring
  have he : 1 + u • A = u • (A - (-u⁻¹) • (1 : Matrix n n ℝ)) := by
    rw [smul_sub, smul_smul, mul_neg, mul_inv_cancel₀ hu, neg_one_smul,
      sub_neg_eq_add, add_comm]
  have hU : IsUnit (1 + u • A) := by
    rw [he]
    exact (isUnit_shift_real hn).smul (Units.mk0 u hu)
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hU)

/-- For zero deformation and `p > 0`, admissibility means avoiding zero and
every scaled population eigenvalue. -/
theorem ky_mem_admD_iff {p : ℕ} (hp : 0 < p) (hA : Aᵀ = A) (h : ℝ) :
    h ∈ admD (0 : Matrix (Fin p) (Fin p) ℝ) A ↔
      h ≠ 0 ∧ ∀ i, h - kyS p hA i ≠ 0 := by
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  constructor
  · intro hh
    obtain ⟨h0, hd⟩ := ky_admissible hp hA hh
    refine ⟨h0, fun i hz => hd i ?_⟩
    have he : kyS p hA i = h := by linarith
    rw [he]
    field_simp
    ring
  · rintro ⟨h0, hs⟩
    refine ⟨by simpa only [spectrum.zero_eq, mem_singleton_iff] using h0, ?_⟩
    apply ky_det_of_eigen hA
    intro i hz
    apply hs i
    rw [ky_mtilde_zero] at hz
    dsimp [kyS]
    rw [div_mul_eq_mul_div]
    field_simp at hz
    linarith

theorem kyX_eq_kyF {p : ℕ} (hA : Aᵀ = A) {h : ℝ}
    (h0 : h ≠ 0) :
    kyX p (kyS p hA) h = kyF p hA (-1 / h) := by
  rw [kyX, kyF]
  have he : -1 / (-1 / h) = h := by field_simp
  rw [he]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  have hd : 1 + (-1 / h) * kyS p hA i = (h - kyS p hA i) / h := by
    field_simp
    ring
  rw [hd, div_div_eq_mul_div]
  ring

/-- The reciprocal scalar map equals the matrix trace map throughout the
admissible domain for zero deformation and `p > 0`. -/
theorem ky_xtilde_eq {p : ℕ} (hp : 0 < p) (hA : Aᵀ = A) {h : ℝ}
    (hh : h ∈ admD (0 : Matrix (Fin p) (Fin p) ℝ) A) :
    xtilde (0 : Matrix (Fin p) (Fin p) ℝ) A h = kyX p (kyS p hA) h := by
  have h0 := ((ky_mem_admD_iff hp hA h).mp hh).1
  rw [xtilde_eq_kyF hp hA hh, kyX_eq_kyF hA h0]

theorem ky_xtilde_hasDerivAt {p : ℕ} (hp : 0 < p) (hA : Aᵀ = A) {h : ℝ}
    (hh : h ∈ admD (0 : Matrix (Fin p) (Fin p) ℝ) A) :
    HasDerivAt (xtilde (0 : Matrix (Fin p) (Fin p) ℝ) A) (kyD p (kyS p hA) h) h := by
  refine (kyX_hasDerivAt ((ky_mem_admD_iff hp hA h).mp hh).2).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_admD (by simp) hA).mem_nhds hh] with t ht
  exact ky_xtilde_eq hp hA ht

theorem ky_xtilde_deriv2 {p : ℕ} (hp : 0 < p) (hA : Aᵀ = A) {h : ℝ}
    (hh : h ∈ admD (0 : Matrix (Fin p) (Fin p) ℝ) A) :
    deriv (deriv (xtilde (0 : Matrix (Fin p) (Fin p) ℝ) A)) h =
      kyDD p (kyS p hA) h := by
  have he : deriv (xtilde (0 : Matrix (Fin p) (Fin p) ℝ) A) =ᶠ[𝓝 h]
      kyD p (kyS p hA) := by
    filter_upwards [(isOpen_admD (by simp) hA).mem_nhds hh] with t ht
    exact (ky_xtilde_hasDerivAt hp hA ht).deriv
  rw [he.deriv_eq]
  exact (kyD_hasDerivAt ((ky_mem_admD_iff hp hA h).mp hh).2).deriv

end AnisotropicLocalLaws
