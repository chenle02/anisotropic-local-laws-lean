import AnisotropicLocalLaws.Component.BulkExample
import AnisotropicLocalLaws.Dyson.DensityOnComponents
import AnisotropicLocalLaws.Edge.DensityFromImaginaryPart

/-! # The balanced signed diagonal model

`signedA` is diagonal with equally many entries equal to one and minus one.
`signed_phi` computes its scalar auxiliary map.
`signed_mdet` expresses the Stieltjes function as the negative reciprocal of the parameter.
-/

open MeasureTheory Filter Set Finset
open scoped Matrix Matrix.Norms.L2Operator Topology BigOperators

namespace AnisotropicLocalLaws

/-- A diagonal matrix with equally many entries equal to one and minus one. -/
def signedA (k : ℕ) : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ :=
  Matrix.diagonal (Sum.elim (fun _ => 1) (fun _ => -1))

theorem signedA_symm (k : ℕ) : (signedA k)ᵀ = signedA k :=
  Matrix.diagonal_transpose _

theorem signed_trace (k : ℕ) (hk : 1 ≤ k) (z q : ℂ) :
    ninv (Fin k ⊕ Fin k) * Matrix.trace
      (Mof (0 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ) z q) = (q - z)⁻¹ := by
  have h : Mof (0 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ) z q =
      (q - z)⁻¹ • 1 := by
    rw [Mof, ← inv_smul_one_id]
    congr 1
    simp
  rw [h, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, ninv]
  have hcard : (Fintype.card (Fin k ⊕ Fin k) : ℂ) ≠ 0 := by
    simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
    have : (0 : ℝ) < k + k := by exact_mod_cast (by omega : 0 < k + k)
    exact_mod_cast this.ne'
  field_simp

theorem signed_phi (k : ℕ) (hk : 1 ≤ k) {s : ℂ}
    (hplus : 1 + s ≠ 0) (hminus : 1 - s ≠ 0) :
    phi (signedA k) s = ((1 + s)⁻¹ - (1 - s)⁻¹) / 2 := by
  let a : Fin k ⊕ Fin k → ℂ := Sum.elim (fun _ => 1) (fun _ => -1)
  have hcx : cx (signedA k) = Matrix.diagonal a := by
    apply Matrix.ext
    intro i j
    by_cases hij : i = j
    · subst j
      cases i <;> simp [signedA, a, Matrix.map_apply]
    · simp [signedA, a, Matrix.map_apply, hij]
  have hsum : (1 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ) +
      s • Matrix.diagonal a = Matrix.diagonal (fun i => 1 + s * a i) := by
    apply Matrix.ext
    intro i j
    by_cases hij : i = j <;> simp [hij]
  have hi : (Matrix.diagonal (fun i => 1 + s * a i))⁻¹ =
      Matrix.diagonal (fun i => (1 + s * a i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal]
    have heq : (fun i => (1 + s * a i) * (1 + s * a i)⁻¹) = fun _ => (1 : ℂ) := by
      funext i
      cases i
      · simpa only [a, Sum.elim_inl, mul_one] using mul_inv_cancel₀ hplus
      · simpa only [a, Sum.elim_inr, mul_neg, mul_one, ← sub_eq_add_neg] using mul_inv_cancel₀ hminus
    rw [heq]
    exact Matrix.diagonal_one
  rw [phi, Rof, hcx, hsum, hi, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  simp only [Fintype.sum_sum_type, a, Sum.elim_inl, Sum.elim_inr, mul_one, mul_neg,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_mul, neg_one_mul]
  unfold ninv
  simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hminus' : (1 : ℂ) + -s ≠ 0 := by simpa only [sub_eq_add_neg] using hminus
  simp only [sub_eq_add_neg]
  field_simp
  ring

/-- In the upper half-plane, the signed model Stieltjes function is the negative
reciprocal of its deterministic parameter. -/
theorem signed_mdet (k : ℕ) (hk : 1 ≤ k) {z : ℂ} (hz : 0 < z.im) :
    mdet (0 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ) (signedA k) z =
      -(hdet (0 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ) (signedA k) z)⁻¹ := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hs := (mdet_spec (B := (0 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ))
    Matrix.transpose_zero (signedA_symm k) hz).2
  rw [signed_trace k hk] at hs
  calc _ = (phi (signedA k)
      (mdet (0 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ) (signedA k) z) - z)⁻¹ := hs
    _ = _ := by rw [hdet, ← neg_sub, inv_neg]

end AnisotropicLocalLaws
