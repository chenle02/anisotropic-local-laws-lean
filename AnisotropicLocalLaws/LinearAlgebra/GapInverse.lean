import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith

/-! # Inverse bounds from a Hermitian spectral gap

`gap_inverse` proves invertibility of a shifted Hermitian matrix.
A positive lower bound on the distance to every eigenvalue bounds its inverse norm.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace AnisotropicLocalLaws

/-- A Hermitian spectral gap controls the inverse, including real z. -/
theorem gap_inverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (z : ℂ) (g : ℝ)
    (hg : 0 < g) (hgap : ∀ i, g ≤ ‖(hH.eigenvalues i : ℂ)-z‖) :
    IsUnit (H-z•1) ∧ ‖(H-z•1)⁻¹‖ ≤ g⁻¹ := by
  classical
  let U := hH.eigenvectorUnitary
  let a : ι → ℂ := fun i => (hH.eigenvalues i : ℂ)-z
  have ha : ∀ i, a i ≠ 0 := by
    intro i hi
    have hb := hgap i
    change g ≤ ‖a i‖ at hb
    rw [hi, norm_zero] at hb
    linarith
  have hu : (U : Matrix ι ι ℂ)*star (U : Matrix ι ι ℂ)=1 :=
    Unitary.coe_mul_star_self U
  have hv : star (U : Matrix ι ι ℂ)*(U : Matrix ι ι ℂ)=1 :=
    Unitary.coe_star_mul_self U
  have hd : diagonal a = diagonal (RCLike.ofReal ∘ hH.eigenvalues)-z•1 := by
    ext i j
    by_cases h : i=j
    · subst j; simp [a]
    · simp [h]
  have hs : H-z•1=(U : Matrix ι ι ℂ)*diagonal a*star (U : Matrix ι ι ℂ) := by
    change H-z•1=Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U (diagonal a)
    rw [hd, map_sub, map_smul, map_one, ← hH.spectral_theorem]
  have hdiag : IsUnit (diagonal a) := by
    apply (Matrix.isUnit_iff_isUnit_det (diagonal a)).mpr
    apply isUnit_iff_ne_zero.mpr
    simpa [Matrix.det_diagonal] using
      (Finset.prod_ne_zero_iff.mpr (fun i _ => ha i) : (∏ i, a i) ≠ 0)
  have hunit : IsUnit (H-z•1) := by
    rw [hs]
    exact (Unitary.isUnit_coe.mul hdiag).mul
      (show IsUnit (star (U : Matrix ι ι ℂ)) from by
        simpa only [Unitary.coe_star] using (Unitary.isUnit_coe (U := star U)))
  have hi : (diagonal a)⁻¹=diagonal (fun i => (a i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [diagonal_mul_diagonal]
    simp [ha]
  refine ⟨hunit, ?_⟩
  rw [hs, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    Matrix.inv_eq_right_inv hu, Matrix.inv_eq_right_inv hv, hi]
  simp only [← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hg.le)).mpr
  intro i
  rw [norm_inv]
  simpa only [one_div] using (one_div_le_one_div_of_le hg (hgap i))


end AnisotropicLocalLaws
