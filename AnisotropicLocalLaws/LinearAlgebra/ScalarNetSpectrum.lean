import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.Contracting
import AnisotropicLocalLaws.LinearAlgebra.RealNoiseNorm
import AnisotropicLocalLaws.LinearAlgebra.ScalarNet
import AnisotropicLocalLaws.Stieltjes.EmpiricalMeasure
import AnisotropicLocalLaws.Stieltjes.SpectralPoisson

/-! # Spectral formulas for scalar trace maps

`inv_one_add_norm_le` bounds a matrix inverse by a small-norm assumption.
`scalarF1_eq_eigen` and `scalarF2_eq_eigen` express normalized traces as eigenvalue sums.
Their hypotheses keep the relevant denominators nonzero.
-/


open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws.ScalarNetSpectrum

open AnisotropicLocalLaws AnisotropicLocalLaws.ScalarNet

section Neumann

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem inv_one_add_norm_le (A : Matrix n n ℂ) (t : ℂ) (h : ‖t‖ * ‖A‖ ≤ 1 / 2) :
    IsUnit (1 + t • A) ∧ ‖(1 + t • A)⁻¹‖ ≤ 2 := by
  set x : Matrix n n ℂ := -(t • A) with hxdef
  have hx : ‖x‖ ≤ 1 / 2 := by rw [hxdef, norm_neg]; exact (norm_smul_le t A).trans h
  have hx1 : ‖x‖ < 1 := by linarith
  have e : 1 + t • A = 1 - x := by rw [hxdef, sub_neg_eq_add]
  have hu : IsUnit (1 - x) := ⟨Units.oneSub x hx1, rfl⟩
  refine ⟨e ▸ hu, ?_⟩
  rw [e, Matrix.nonsing_inv_eq_ringInverse, ← (hasSum_geom_series_inverse x hx1).tsum_eq]
  refine (tsum_geometric_le_of_norm_lt_one x hx1).trans ?_
  have h1 : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := matrix_identity_norm_le_one
  have h2 : (1 - ‖x‖)⁻¹ ≤ 2 := by
    calc (1 - ‖x‖)⁻¹ ≤ (1 / 2)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
      _ = 2 := by norm_num
  linarith

end Neumann

section ScalarOne

variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p]

omit [Fintype p] in
theorem phys_shift_eq (B : Matrix p p ℂ) (z t2 : ℂ) :
    B - z • 1 - t2 • 1 = B - (z + t2) • (1 : Matrix p p ℂ) := by
  rw [add_smul, sub_sub]

end ScalarOne

section Spectral

variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]

omit [DecidableEq n] in
open Matrix in
/-- The normalized physical trace is a sum of scalar resolvents in an eigenbasis of `B`. -/
theorem scalarF1_eq_eigen {B : Matrix p p ℂ} (hB : B.IsHermitian) {z t2 : ℂ}
    (h : 0 < (z + t2).im) :
    scalarF1 (n := n) B z t2 = (((Fintype.card n : ℝ)⁻¹ : ℝ) : ℂ) *
      ∑ j, ((hB.eigenvalues j : ℂ) - (z + t2))⁻¹ := by
  have hne : ∀ j, (hB.eigenvalues j : ℂ) - (z + t2) ≠ 0 := by
    intro j h0
    have := congrArg Complex.im h0
    simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, Complex.zero_im] at this
    linarith
  rw [scalarF1, phys_shift_eq, EmpiricalMeasure.complex_trace_spectrum B hB _ hne]

open Matrix in
/-- The normalized auxiliary trace is a sum of `-d / (1 + t*d)` over eigenvalues of `A`. -/
theorem scalarF2_eq_eigen {A : Matrix n n ℂ} (hA : A.IsHermitian) {t : ℂ}
    (h : ∀ i, 1 + t * (hA.eigenvalues i : ℂ) ≠ 0) :
    scalarF2 A t = -((((Fintype.card n : ℝ)⁻¹ : ℝ) : ℂ) *
      ∑ i, (hA.eigenvalues i : ℂ) / (1 + t * (hA.eigenvalues i : ℂ))) := by
  let U := hA.eigenvectorUnitary
  let d : n → ℂ := fun i => (hA.eigenvalues i : ℂ)
  have hu : (U : Matrix n n ℂ) * star (U : Matrix n n ℂ) = 1 := Unitary.coe_mul_star_self U
  have hv : star (U : Matrix n n ℂ) * (U : Matrix n n ℂ) = 1 := Unitary.coe_star_mul_self U
  have hA0 : A = (U : Matrix n n ℂ) * diagonal d * star (U : Matrix n n ℂ) := by
    change A = Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) U (diagonal d)
    exact hA.spectral_theorem
  have hP : 1 + t • A = (U : Matrix n n ℂ) * diagonal (fun i => 1 + t * d i) *
      star (U : Matrix n n ℂ) := by
    change 1 + t • A = Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) U (diagonal fun i => 1 + t * d i)
    have hd : (diagonal fun i => 1 + t * d i) = 1 + t • diagonal d := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [hd, map_add, map_one, map_smul]
    exact congrArg (fun M => 1 + t • M) hA.spectral_theorem
  have hi : (diagonal fun i => 1 + t * d i)⁻¹ = diagonal (fun i => (1 + t * d i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [diagonal_mul_diagonal]
    simp [d, h]
  have hinv : (1 + t • A)⁻¹ = (U : Matrix n n ℂ) * diagonal (fun i => (1 + t * d i)⁻¹) *
      star (U : Matrix n n ℂ) := by
    rw [hP, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_eq_right_inv hu,
      Matrix.inv_eq_right_inv hv, hi, Matrix.mul_assoc]
  have hprod : A * (1 + t • A)⁻¹ = (U : Matrix n n ℂ) *
      diagonal (fun i => d i / (1 + t * d i)) * star (U : Matrix n n ℂ) := by
    rw [hinv]
    conv_lhs => rw [hA0]
    have e : (U : Matrix n n ℂ) * diagonal d * star (U : Matrix n n ℂ) *
        ((U : Matrix n n ℂ) * diagonal (fun i => (1 + t * d i)⁻¹) * star (U : Matrix n n ℂ))
        = (U : Matrix n n ℂ) * (diagonal d * (star (U : Matrix n n ℂ) * (U : Matrix n n ℂ)) *
          diagonal (fun i => (1 + t * d i)⁻¹)) * star (U : Matrix n n ℂ) := by
      simp only [Matrix.mul_assoc]
    rw [e, hv, Matrix.mul_one, diagonal_mul_diagonal]
    simp only [div_eq_mul_inv]
  rw [scalarF2, hprod, Matrix.trace_mul_cycle, hv, Matrix.one_mul,
    Matrix.trace_diagonal]

end Spectral


end AnisotropicLocalLaws.ScalarNetSpectrum
