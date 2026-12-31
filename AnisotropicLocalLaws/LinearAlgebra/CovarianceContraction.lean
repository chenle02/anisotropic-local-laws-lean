import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Trace
import AnisotropicLocalLaws.LinearAlgebra.SchurComplement

/-! # Real entry covariance contractions

`realEntryPerturbation` represents one entry in the symmetric linearization.
`real_indexed_covariance_contraction` splits the sum into trace and transpose channels.
`real_entry_matrix_sum` reconstructs the noise matrix from these perturbations.
-/


namespace AnisotropicLocalLaws

/-- A real entry acts through the sum of two matrix units. Expanding its
quadratic response keeps the two diagonal and two exchange contractions. -/
theorem real_entry_four_contractions
    {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Semiring 𝕜]
    (Q : Matrix ι ι 𝕜) (i j : ι) :
    (Matrix.single i j 1 + Matrix.single j i 1) * Q *
        (Matrix.single i j 1 + Matrix.single j i 1) =
      Matrix.single i i (Q j j) + Matrix.single j j (Q i i) +
        Matrix.single i j (Q j i) + Matrix.single j i (Q i j) := by
  simp only [add_mul, mul_add, Matrix.single_mul_mul_single, one_mul, mul_one]
  ac_rfl

/-- Perturbation of one real entry, with block order physical/auxiliary/auxiliary.
Each pair (i,mu) is counted once; its symmetric matrix position is not a
second independent coordinate. -/
def realEntryPerturbation {p n 𝕜 : Type*} [DecidableEq p] [DecidableEq n]
    [Zero 𝕜] [One 𝕜] [Add 𝕜] (i : n) (mu : p) :
    Matrix (p ⊕ (n ⊕ n)) (p ⊕ (n ⊕ n)) 𝕜 :=
  Matrix.single (Sum.inl mu) (Sum.inr (Sum.inl i)) 1 +
    Matrix.single (Sum.inr (Sum.inl i)) (Sum.inl mu) 1

/-- The two trace channels, before the variance normalization. -/
def traceChannels {p n 𝕜 : Type*} [Fintype p] [Fintype n]
    [DecidableEq p] [DecidableEq n] [AddCommMonoid 𝕜]
    (Q : Matrix (p ⊕ (n ⊕ n)) (p ⊕ (n ⊕ n)) 𝕜) :
    Matrix (p ⊕ (n ⊕ n)) (p ⊕ (n ⊕ n)) 𝕜 :=
  Matrix.fromBlocks
    (Matrix.diagonal fun _ : p => Matrix.trace (Q.submatrix
      (fun i : n => Sum.inr (Sum.inl i)) (fun i : n => Sum.inr (Sum.inl i))))
    0 0 (Matrix.fromBlocks
      (Matrix.diagonal fun _ : n => Matrix.trace (Q.submatrix Sum.inl Sum.inl))
      0 0 (0 : Matrix n n 𝕜))

/-- The two transpose channels, before the variance normalization. -/
def transposeChannels {p n 𝕜 : Type*} [Zero 𝕜]
    (Q : Matrix (p ⊕ (n ⊕ n)) (p ⊕ (n ⊕ n)) 𝕜) :
    Matrix (p ⊕ (n ⊕ n)) (p ⊕ (n ⊕ n)) 𝕜 :=
  Matrix.of fun a b => match a, b with
    | Sum.inl mu, Sum.inr (Sum.inl i) => Q (Sum.inr (Sum.inl i)) (Sum.inl mu)
    | Sum.inr (Sum.inl i), Sum.inl mu => Q (Sum.inl mu) (Sum.inr (Sum.inl i))
    | _, _ => 0

/-- The full indexed contraction, including the off-diagonal transpose terms.
Q is arbitrary and need not be symmetric. -/
theorem real_indexed_covariance_contraction
    {p n 𝕜 : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
    [Semiring 𝕜] (Q : Matrix (p ⊕ (n ⊕ n)) (p ⊕ (n ⊕ n)) 𝕜) :
    (∑ i : n, ∑ mu : p, realEntryPerturbation i mu * Q * realEntryPerturbation i mu) =
      traceChannels Q + transposeChannels Q := by
  simp only [realEntryPerturbation, real_entry_four_contractions]
  ext (a | a | a) (b | b | b) <;>
    simp [traceChannels, transposeChannels, Matrix.single, Matrix.diagonal,
      Matrix.trace, Matrix.submatrix, Matrix.sum_apply, Matrix.add_apply, Matrix.of_apply,
      ite_and]

/-- Scaling the indexed contraction gives the scaled trace and transpose channels. -/
theorem normalized_real_indexed_covariance
    {p n 𝕜 : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
    [Semiring 𝕜] (Q : Matrix (p ⊕ (n ⊕ n)) (p ⊕ (n ⊕ n)) 𝕜) (c : 𝕜) :
    c • (∑ i : n, ∑ mu : p,
      realEntryPerturbation i mu * Q * realEntryPerturbation i mu) =
      c • traceChannels Q + c • transposeChannels Q := by
  rw [real_indexed_covariance_contraction, smul_add]

/-- The exchange vanishes at any proxy with zero physical/auxiliary blocks. -/
theorem transposeChannels_block_diagonal
    {p n 𝕜 : Type*} [Zero 𝕜]
    (D : Matrix p p 𝕜) (K : Matrix (n ⊕ n) (n ⊕ n) 𝕜) :
    transposeChannels (Matrix.fromBlocks D 0 0 K) = 0 := by
  ext (a | a | a) (b | b | b) <;> simp [transposeChannels]

/-- The noise block of the original pencil, assembled from rectangular X. -/
def realNoiseMatrix {p n 𝕜 : Type*} [Zero 𝕜] (X : Matrix n p 𝕜) :
    Matrix (p ⊕ (n ⊕ n)) (p ⊕ (n ⊕ n)) 𝕜 :=
  Matrix.fromBlocks 0 (rowPair X.transpose (0 : Matrix p n 𝕜))
    (colPair X (0 : Matrix n p 𝕜)) 0

/-- Each real coordinate contributes exactly one symmetric perturbation. -/
theorem real_entry_matrix_sum
    {p n 𝕜 : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
    [Semiring 𝕜] (X : Matrix n p 𝕜) :
    (∑ i : n, ∑ mu : p, X i mu • realEntryPerturbation i mu) = realNoiseMatrix X := by
  ext (a | a | a) (b | b | b) <;>
    simp [realEntryPerturbation, realNoiseMatrix, Matrix.sum_apply,
      Matrix.single, Matrix.of_apply, ite_and]

end AnisotropicLocalLaws
