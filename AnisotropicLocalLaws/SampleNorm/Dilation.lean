import Mathlib.Analysis.SpecialFunctions.Pow.Real
import AnisotropicLocalLaws.LinearAlgebra.PencilNorm

/-! # Hermitian dilation of a rectangular matrix

`dilation` places a matrix and its adjoint in the off-diagonal blocks.
`dilation_sq` computes its square, and `dilation_norm` identifies its operator norm
with that of the original matrix. `submatrix_norm_le` shows that injective row and
column restrictions contract the operator norm.
This dilation is used in the trace-moment method of Erdős, Knowles and collaborators.
-/

open scoped Matrix Matrix.Norms.L2Operator BigOperators ComplexInnerProductSpace

namespace AnisotropicLocalLaws.SampleDilation

section Dilation

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]

/-- The Hermitian block matrix `[[0, Xᴴ], [X, 0]]`. -/
def dilation (X : Matrix n p ℂ) : Matrix (p ⊕ n) (p ⊕ n) ℂ :=
  Matrix.fromBlocks 0 Xᴴ X 0

omit [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p] in
theorem dilation_conjTranspose (X : Matrix n p ℂ) : (dilation X)ᴴ = dilation X := by
  simp [dilation, Matrix.fromBlocks_conjTranspose]

omit [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p] in
/-- The dilation of every complex rectangular matrix is Hermitian. -/
theorem dilation_isHermitian (X : Matrix n p ℂ) : (dilation X).IsHermitian :=
  dilation_conjTranspose X

/-- The square of the dilation is block diagonal with Gram matrices `XᴴX` and `XXᴴ`. -/
theorem dilation_sq (X : Matrix n p ℂ) :
    dilation X * dilation X = Matrix.fromBlocks (Xᴴ * X) 0 0 (X * Xᴴ) := by
  simp [dilation, Matrix.fromBlocks_multiply]

omit [DecidableEq n] [DecidableEq p] in
theorem dilation_mulVec (X : Matrix n p ℂ) (u : p → ℂ) (v : n → ℂ) :
    dilation X *ᵥ Sum.elim u v = Sum.elim (Xᴴ *ᵥ v) (X *ᵥ u) := by
  simp [dilation, Matrix.fromBlocks_mulVec]

omit [DecidableEq n] in
theorem gram_norm_le (X : Matrix n p ℂ) : ‖Xᴴ * X‖ ≤ ‖X‖ ^ 2 := by
  rw [Matrix.l2_opNorm_conjTranspose_mul_self, pow_two]

theorem cogram_norm_le (X : Matrix n p ℂ) : ‖X * Xᴴ‖ ≤ ‖X‖ ^ 2 := by
  have h : X * Xᴴ = (Xᴴ)ᴴ * Xᴴ := by simp
  rw [h, Matrix.l2_opNorm_conjTranspose_mul_self, Matrix.l2_opNorm_conjTranspose, pow_two]

/-- Half of the norm identity, through the square: the dilation's norm is at
most `‖X‖`. -/
theorem dilation_norm_le (X : Matrix n p ℂ) : ‖dilation X‖ ≤ ‖X‖ := by
  have hsq : ‖dilation X‖ * ‖dilation X‖
      = ‖Matrix.fromBlocks (Xᴴ * X) (0 : Matrix p n ℂ) 0 (X * Xᴴ)‖ := by
    rw [← dilation_sq]
    conv_lhs => rw [← Matrix.l2_opNorm_conjTranspose_mul_self (dilation X)]
    rw [dilation_conjTranspose]
  have hle : ‖Matrix.fromBlocks (Xᴴ * X) (0 : Matrix p n ℂ) 0 (X * Xᴴ)‖ ≤ ‖X‖ ^ 2 :=
    blockDiagonal_norm_le _ _ (‖X‖ ^ 2) (sq_nonneg _) (gram_norm_le X) (cogram_norm_le X)
  have h2 : ‖dilation X‖ * ‖dilation X‖ ≤ ‖X‖ ^ 2 := hsq ▸ hle
  nlinarith [norm_nonneg (dilation X), norm_nonneg X]

/-- The other half: embedding a vector in the first block shows the dilation is
at least as large. -/
theorem norm_le_dilation (X : Matrix n p ℂ) : ‖X‖ ≤ ‖dilation X‖ := by
  apply matrix_norm_le_of_energy _ _ (norm_nonneg (dilation X))
  intro u
  have key : dilation X *ᵥ Sum.elim u (0 : n → ℂ) = Sum.elim (0 : p → ℂ) (X *ᵥ u) := by
    rw [dilation_mulVec]
    simp
  have h := vectorEnergy_mulVec_le (dilation X) (Sum.elim u (0 : n → ℂ))
    ‖dilation X‖ (norm_nonneg _) le_rfl
  rw [key] at h
  have e1 : vectorEnergy (Sum.elim (0 : p → ℂ) (X *ᵥ u)) = vectorEnergy (X *ᵥ u) := by
    rw [vectorEnergy_sum]
    simp [vectorEnergy]
  have e2 : vectorEnergy (Sum.elim u (0 : n → ℂ)) = vectorEnergy u := by
    rw [vectorEnergy_sum]
    simp [vectorEnergy]
  rw [e1, e2] at h
  exact h

/-- The dilation and the rectangular matrix have the same operator norm. -/
theorem dilation_norm (X : Matrix n p ℂ) : ‖dilation X‖ = ‖X‖ :=
  le_antisymm (dilation_norm_le X) (norm_le_dilation X)

/-- Restricting rows and columns along injective maps does not increase the operator norm. -/
theorem submatrix_norm_le {n' p' : Type*} [Fintype n'] [Fintype p'] [DecidableEq p']
    (X : Matrix n p ℂ) (f : n' → n) (g : p' → p)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ‖X.submatrix f g‖ ≤ ‖X‖ := by
  classical
  apply matrix_norm_le_of_energy _ _ (norm_nonneg X)
  intro v
  set w : p → ℂ := Function.extend g v 0 with hwdef
  have hwg : ∀ j', w (g j') = v j' := fun j' => hg.extend_apply v 0 j'
  have hw0 : ∀ j ∉ Finset.univ.image g, w j = 0 := by
    intro j hj
    rw [hwdef]
    apply Function.extend_apply'
    rintro ⟨j', rfl⟩
    exact hj (Finset.mem_image_of_mem g (Finset.mem_univ j'))
  have hrow : ∀ i : n, ∑ j, X i j * w j = ∑ j', X i (g j') * v j' := by
    intro i
    calc ∑ j, X i j * w j
        = ∑ j ∈ Finset.univ.image g, X i j * w j := by
          refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
          intro j _ hj
          rw [hw0 j hj, mul_zero]
      _ = ∑ j', X i (g j') * w (g j') :=
          Finset.sum_image (fun a _ b _ hab => hg hab)
      _ = ∑ j', X i (g j') * v j' := by simp_rw [hwg]
  have hmul : ∀ i', (X.submatrix f g *ᵥ v) i' = (X *ᵥ w) (f i') := by
    intro i'
    simp only [Matrix.mulVec, Matrix.submatrix_apply, dotProduct]
    exact (hrow (f i')).symm
  have hwe : vectorEnergy w = vectorEnergy v := by
    unfold vectorEnergy
    calc ∑ j, ‖w j‖ ^ 2
        = ∑ j ∈ Finset.univ.image g, ‖w j‖ ^ 2 := by
          refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
          intro j _ hj
          rw [hw0 j hj, norm_zero]
          simp
      _ = ∑ j', ‖w (g j')‖ ^ 2 := Finset.sum_image (fun a _ b _ hab => hg hab)
      _ = ∑ j', ‖v j'‖ ^ 2 := by simp_rw [hwg]
  have henergy : vectorEnergy (X.submatrix f g *ᵥ v) ≤ vectorEnergy (X *ᵥ w) := by
    unfold vectorEnergy
    calc ∑ i', ‖(X.submatrix f g *ᵥ v) i'‖ ^ 2
        = ∑ i', ‖(X *ᵥ w) (f i')‖ ^ 2 := by simp_rw [hmul]
      _ = ∑ i ∈ Finset.univ.image f, ‖(X *ᵥ w) i‖ ^ 2 :=
          (Finset.sum_image (f := fun i => ‖(X *ᵥ w) i‖ ^ 2)
            (fun a _ b _ hab => hf hab)).symm
      _ ≤ ∑ i, ‖(X *ᵥ w) i‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => by positivity)
  calc vectorEnergy (X.submatrix f g *ᵥ v)
      ≤ vectorEnergy (X *ᵥ w) := henergy
    _ ≤ ‖X‖ ^ 2 * vectorEnergy w :=
        vectorEnergy_mulVec_le X w ‖X‖ (norm_nonneg _) le_rfl
    _ = ‖X‖ ^ 2 * vectorEnergy v := by rw [hwe]

end Dilation

end AnisotropicLocalLaws.SampleDilation
