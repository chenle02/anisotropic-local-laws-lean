import AnisotropicLocalLaws.CovarianceEdge.Definitions

/-! # Reciprocal coordinates for zero deformation

`ky_mtilde_zero` computes the real resolvent trace when the deformation is zero.
`ky_admissible` excludes the poles after the substitution `x = -1/h`.
`xtilde_eq_kyF` identifies the matrix trace map with the scalar covariance map.
-/

open scoped Matrix Matrix.Norms.L2Operator BigOperators Topology

namespace AnisotropicLocalLaws

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}

omit [DecidableEq n] in
/-- For zero deformation, the real resolvent trace is `-(p / Fintype.card n) / h`. -/
theorem ky_mtilde_zero (p : ℕ) (h : ℝ) :
    mtilde n (0 : Matrix (Fin p) (Fin p) ℝ) h =
      -((p : ℝ) / Fintype.card n) / h := by
  have he : (0 : Matrix (Fin p) (Fin p) ℝ) - h • 1 = (-h) • 1 := by simp
  have hi (c : ℝ) : (c • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ = c⁻¹ • 1 := by
    by_cases hc : c = 0
    · simp [hc]
    · apply Matrix.inv_eq_right_inv
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc,
        one_smul, mul_one]
  rw [mtilde, he, hi, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    smul_eq_mul, inv_neg]
  ring

/-- For zero deformation and `p > 0`, admissibility excludes zero and the
population poles in the reciprocal coordinate. -/
theorem ky_admissible {p : ℕ} (hp : 0 < p) (hA : Aᵀ = A) {h : ℝ}
    (hh : h ∈ admD (0 : Matrix (Fin p) (Fin p) ℝ) A) :
    h ≠ 0 ∧ ∀ i, 1 + (-1 / h) * kyS p hA i ≠ 0 := by
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  have h0 : h ≠ 0 := by
    intro he
    apply hh.1
    rw [he, spectrum.zero_eq]
    rfl
  refine ⟨h0, fun i => ?_⟩
  have hAh := real_symmetric_matrix_hermitian A hA
  have hd := one_add_eig_ne hAh hh.2 (Fintype.equivOfCardEq (Fintype.card_fin _) i)
  rw [← eigList_eq hA hAh, ky_mtilde_zero] at hd
  convert hd using 1
  dsimp [kyS]
  ring

/-- On the admissible domain with zero deformation and `p > 0`, the real
parameter map equals `kyF p hA (-1 / h)`. -/
theorem xtilde_eq_kyF {p : ℕ} (hp : 0 < p) (hA : Aᵀ = A) {h : ℝ}
    (hh : h ∈ admD (0 : Matrix (Fin p) (Fin p) ℝ) A) :
    xtilde (0 : Matrix (Fin p) (Fin p) ℝ) A h = kyF p hA (-1 / h) := by
  have h0 := (ky_admissible hp hA hh).1
  have hp' : (p : ℝ) ≠ 0 := by positivity
  have he : xtilde (0 : Matrix (Fin p) (Fin p) ℝ) A h =
      h + phiA (eigList hA) (Fintype.card n)
        (-((p : ℝ) / Fintype.card n) / h) := by
    have hd : (1 + (-((p : ℝ) / Fintype.card n) / h) • A).det ≠ 0 := by
      simpa only [ky_mtilde_zero] using hh.2
    rw [phiA_eq_phiReal hA hd, xtilde, phiReal, ky_mtilde_zero]
  rw [he, kyF, phiA]
  have ht : -1 / (-1 / h) = h := by field_simp
  rw [ht, Finset.mul_sum, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hd := (ky_admissible hp hA hh).2 i
  dsimp [kyS] at hd ⊢
  field_simp

end AnisotropicLocalLaws
