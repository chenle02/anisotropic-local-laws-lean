import AnisotropicLocalLaws.LinearAlgebra.CovarianceContraction
import AnisotropicLocalLaws.LinearAlgebra.ProjectedWard

/-! # Block diagonal deterministic proxy

`blockProxy` combines the physical and auxiliary inverse blocks.
`blockProxy_right_inverse` proves its inverse equation under block invertibility.
`originalPencil_eq_deterministic_add_noise` separates the deterministic and noise matrices.
-/


open scoped Matrix

namespace AnisotropicLocalLaws

noncomputable def auxiliaryProxy {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (w : ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  let Q := (1 + w • A)⁻¹
  Matrix.fromBlocks (-A * Q) Q Q (w • Q)

def traceDiagonal {p n : Type*} [DecidableEq p] [DecidableEq n]
    (w1 w2 : ℂ) : Matrix (p ⊕ (n ⊕ n)) (p ⊕ (n ⊕ n)) ℂ :=
  Matrix.fromBlocks (w2 • 1) 0 0
    (Matrix.fromBlocks (w1 • (1 : Matrix n n ℂ)) 0 0 0)

def deterministicPencil {p n : Type*} [DecidableEq p] [DecidableEq n]
    (B : Matrix p p ℂ) (A : Matrix n n ℂ) (z : ℂ) :
    Matrix (p ⊕ (n ⊕ n)) (p ⊕ (n ⊕ n)) ℂ :=
  Matrix.fromBlocks (B - z • 1) 0 0 (auxiliaryBlock A)

noncomputable def blockProxy {p n : Type*} [Fintype p] [Fintype n]
    [DecidableEq p] [DecidableEq n]
    (B : Matrix p p ℂ) (A : Matrix n n ℂ) (z w1 w2 : ℂ) :
    Matrix (p ⊕ (n ⊕ n)) (p ⊕ (n ⊕ n)) ℂ :=
  Matrix.fromBlocks (B - z • 1 - w2 • 1)⁻¹ 0 0 (auxiliaryProxy A w1)

theorem auxiliaryProxy_right_inverse {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (w : ℂ) (hu : IsUnit (1 + w • A)) :
    Matrix.fromBlocks (-(w • (1 : Matrix n n ℂ))) 1 1 A * auxiliaryProxy A w = 1 := by
  have hi := Matrix.mul_nonsing_inv (1 + w • A) (Matrix.isUnit_iff_isUnit_det _ |>.mp hu)
  have he : (1 + w • A)⁻¹ + w • (A * (1 + w • A)⁻¹) = 1 := by
    simpa only [add_mul, one_mul, Matrix.smul_mul] using hi
  simp only [auxiliaryProxy, Matrix.fromBlocks_multiply, Matrix.smul_mul,
    Matrix.mul_smul, one_mul, neg_mul, smul_neg,
    neg_neg, neg_add_cancel, he, add_comm (w • (A * (1 + w • A)⁻¹)),
    Matrix.fromBlocks_one]

theorem proxyPencil_blocks {p n : Type*} [DecidableEq p] [DecidableEq n]
    (B : Matrix p p ℂ) (A : Matrix n n ℂ) (z w1 w2 : ℂ) :
    deterministicPencil B A z - traceDiagonal (p := p) (n := n) w1 w2 =
      Matrix.fromBlocks (B - z • 1 - w2 • 1) 0 0
        (Matrix.fromBlocks (-(w1 • (1 : Matrix n n ℂ))) 1 1 A) := by
  simp [deterministicPencil, traceDiagonal, auxiliaryBlock,
    sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]

theorem blockProxy_right_inverse {p n : Type*} [Fintype p] [Fintype n]
    [DecidableEq p] [DecidableEq n]
    (B : Matrix p p ℂ) (A : Matrix n n ℂ) (z w1 w2 : ℂ)
    (hA : IsUnit (1 + w1 • A)) (hB : IsUnit (B - z • 1 - w2 • 1)) :
    (deterministicPencil B A z - traceDiagonal w1 w2) * blockProxy B A z w1 w2 = 1 := by
  rw [proxyPencil_blocks, blockProxy, Matrix.fromBlocks_multiply]
  simp [Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hB),
    auxiliaryProxy_right_inverse A w1 hA]

theorem originalPencil_eq_deterministic_add_noise
    {p n : Type*} [Fintype n] [DecidableEq p] [DecidableEq n]
    (B : Matrix p p ℂ) (A : Matrix n n ℂ) (X : Matrix n p ℂ) (z : ℂ) :
    originalPencil B A X z = deterministicPencil B A z + realNoiseMatrix X := by
  simp [originalPencil, deterministicPencil, realNoiseMatrix, Matrix.fromBlocks_add]

end AnisotropicLocalLaws
