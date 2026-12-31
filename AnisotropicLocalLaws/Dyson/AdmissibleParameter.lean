import AnisotropicLocalLaws.LinearAlgebra.GapInverse
import AnisotropicLocalLaws.LinearAlgebra.HermitianEigenvalueBound
import AnisotropicLocalLaws.LinearAlgebra.RealComplexNorm
import AnisotropicLocalLaws.LinearAlgebra.RealMapNorm
import AnisotropicLocalLaws.Resolvent.ModelBounds

/-! # The real resolvent parameter and its admissible domain

`mtilde` is the normalized trace of the real resolvent of B.
`admD` excludes the spectrum of B and the zeros of det(I + m̃ A).
`mtilde_eq_pbTrace` expresses this trace through eigenvalues, and
`norm_Rof_le_of_eig` bounds the inverse of I + uA using spectral separation.
-/

open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

open TraceFunctional (pbTrace)

/-- The normalized trace `n⁻¹ Tr (B - hI)⁻¹` for real `h`. -/
noncomputable def mtilde (n : Type*) [Fintype n] {p : Type*} [Fintype p] [DecidableEq p]
    (B : Matrix p p ℝ) (h : ℝ) : ℝ :=
  (Fintype.card n : ℝ)⁻¹ * Matrix.trace ((B - h • (1 : Matrix p p ℝ))⁻¹)

/-- The admissible domain `𝒟 = {h ∈ ℝ \ spec(B) : det(I + m̃(h) A) ≠ 0}`. -/
def admD {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
    (B : Matrix p p ℝ) (A : Matrix n n ℝ) : Set ℝ :=
  {h | h ∉ spectrum ℝ B ∧ (1 + mtilde n B h • A).det ≠ 0}

section Complexify
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem det_cx (M : Matrix ι ι ℝ) : (cx M).det = ((M.det : ℝ) : ℂ) :=
  (Complex.ofRealHom.map_det M).symm

theorem isUnit_cx_iff_real (M : Matrix ι ι ℝ) : IsUnit (cx M) ↔ IsUnit M := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, det_cx, isUnit_iff_ne_zero,
    isUnit_iff_ne_zero, Complex.ofReal_ne_zero]

theorem cx_inv {M : Matrix ι ι ℝ} (h : IsUnit M) : cx M⁻¹ = (cx M)⁻¹ := by
  symm
  apply Matrix.inv_eq_right_inv
  have h1 : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h)
  have h2 := congrArg (Complex.ofRealHom.mapMatrix (m := ι)) h1
  rw [map_mul, map_one] at h2
  exact h2

omit [Fintype ι] in
theorem cx_sub_real_smul (M : Matrix ι ι ℝ) (h : ℝ) :
    cx (M - h • (1 : Matrix ι ι ℝ)) = cx M - (h : ℂ) • (1 : Matrix ι ι ℂ) := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

omit [Fintype ι] in
theorem cx_one_add_real_smul (M : Matrix ι ι ℝ) (u : ℝ) :
    cx (1 + u • M) = 1 + (u : ℂ) • cx M := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

/-- The spectrum of the real matrix is the set of eigenvalues used by the library. -/
theorem mem_spectrum_iff_eig {M : Matrix ι ι ℝ} (hM : (cx M).IsHermitian) (h : ℝ) :
    h ∈ spectrum ℝ M ↔ ∃ j, hM.eigenvalues j = h := by
  have h1 : h ∈ spectrum ℝ M ↔ h ∈ spectrum ℝ (cx M) := by
    have e : cx (algebraMap ℝ (Matrix ι ι ℝ) h - M) =
        algebraMap ℝ (Matrix ι ι ℂ) h - cx M := by
      ext i j
      by_cases hij : i = j <;> simp [hij, Matrix.algebraMap_matrix_apply]
    rw [spectrum.mem_iff, spectrum.mem_iff, ← e, isUnit_cx_iff_real]
  rw [h1, hM.spectrum_real_eq_range_eigenvalues, Set.mem_range]

theorem isUnit_shift_real {M : Matrix ι ι ℝ} {h : ℝ} (hh : h ∉ spectrum ℝ M) :
    IsUnit (M - h • (1 : Matrix ι ι ℝ)) := by
  have h1 := spectrum.notMem_iff.mp hh
  rw [Algebra.algebraMap_eq_smul_one] at h1
  rw [← neg_sub]
  exact h1.neg

/-- The operator norm does not change under `ℝ ⊂ ℂ`. -/
theorem norm_cx (M : Matrix ι ι ℝ) : ‖cx M‖ = ‖M‖ :=
  le_antisymm (RealComplexNorm.norm_map_ofReal_le M)
    (RealMapNorm.norm_le_norm_map_ofReal M)

end Complexify

section Spectral
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ}

omit [DecidableEq n] in
/-- `m̃(h) = n⁻¹ ∑ (b_j - h)⁻¹`. -/
theorem mtilde_eq_pbTrace (hB : (cx B).IsHermitian) {h : ℝ} (hh : h ∉ spectrum ℝ B) :
    mtilde n B h = pbTrace (Fintype.card n : ℝ) hB.eigenvalues h := by
  have hne : ∀ j, ((hB.eigenvalues j : ℝ) : ℂ) - (h : ℂ) ≠ 0 := fun j h0 =>
    hh ((mem_spectrum_iff_eig hB h).mpr ⟨j, by exact_mod_cast sub_eq_zero.mp h0⟩)
  have h1 := EmpiricalMeasure.complex_trace_spectrum (cx B) hB (h : ℂ) hne
  rw [← cx_sub_real_smul, ← cx_inv (isUnit_shift_real hh)] at h1
  have h2 : Matrix.trace (cx (B - h • (1 : Matrix p p ℝ))⁻¹) =
      ((Matrix.trace (B - h • (1 : Matrix p p ℝ))⁻¹ : ℝ) : ℂ) := by
    simp [Matrix.trace]
  rw [h2] at h1
  have h3 : Matrix.trace (B - h • (1 : Matrix p p ℝ))⁻¹ = ∑ j, (hB.eigenvalues j - h)⁻¹ := by
    exact_mod_cast h1
  rw [mtilde, h3, pbTrace]

/-- `det(I + uA) ≠ 0` excludes `1 + a_i u = 0`. -/
theorem one_add_eig_ne (hA : (cx A).IsHermitian) {u : ℝ} (h : (1 + u • A).det ≠ 0) (i : n) :
    1 + hA.eigenvalues i * u ≠ 0 := by
  intro h0
  have hu : u ≠ 0 := by rintro rfl; simp at h0
  have hs := (mem_spectrum_iff_eig hA (hA.eigenvalues i)).mpr ⟨i, rfl⟩
  refine spectrum.mem_iff.mp hs ?_
  have e : algebraMap ℝ (Matrix n n ℝ) (hA.eigenvalues i) - A = (-u⁻¹) • (1 + u • A) := by
    have h1 : hA.eigenvalues i = -u⁻¹ := by field_simp; linarith
    rw [Algebra.algebraMap_eq_smul_one, h1, smul_add, smul_smul, neg_mul, inv_mul_cancel₀ hu,
      neg_one_smul, sub_eq_add_neg]
  rw [e]
  exact ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)).smul
    (Units.mk0 (-u⁻¹) (neg_ne_zero.mpr (inv_ne_zero hu)))

/-- `‖(I + uA)⁻¹‖ ≤ g⁻¹` if `|1 + a_i u| ≥ g` for every eigenvalue `a_i` and `0 < g ≤ 1`. -/
theorem norm_Rof_le_of_eig (hA : (cx A).IsHermitian) {u : ℂ} {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1)
    (h : ∀ i, g ≤ ‖1 + (hA.eigenvalues i : ℂ) * u‖) : ‖Rof A u‖ ≤ g⁻¹ := by
  by_cases hu : u = 0
  · rw [Rof, hu, zero_smul, add_zero, inv_one]
    exact matrix_identity_norm_le_one.trans ((one_le_inv₀ hg).mpr hg1)
  have hu' : 0 < ‖u‖ := norm_pos_iff.mpr hu
  obtain ⟨hX, hn⟩ := gap_inverse (cx A) hA (-u⁻¹) (g / ‖u‖) (by positivity) fun i => by
    rw [div_le_iff₀ hu', ← norm_mul]
    refine (h i).trans (le_of_eq (congrArg _ ?_))
    field_simp
    ring
  set X := cx A - (-u⁻¹) • (1 : Matrix n n ℂ) with hXd
  have hr : X * X⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hX)
  have e : 1 + u • cx A = u • X := by
    rw [hXd, smul_sub, smul_smul, mul_neg, mul_inv_cancel₀ hu, neg_one_smul, sub_neg_eq_add,
      add_comm]
  have e2 : Rof A u = u⁻¹ • X⁻¹ := by
    rw [Rof, e]
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hu, one_smul, hr]
  rw [e2, norm_smul, norm_inv]
  calc ‖u‖⁻¹ * ‖X⁻¹‖ ≤ ‖u‖⁻¹ * (g / ‖u‖)⁻¹ := by gcongr
    _ = g⁻¹ := by field_simp

end Spectral

end AnisotropicLocalLaws
