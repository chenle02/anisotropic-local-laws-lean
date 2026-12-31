import Mathlib
import ChallengeDefs.LinearAlgebra.SchurComplement

/-! Definitions copied from `AnisotropicLocalLaws.LinearAlgebra.CovarianceContraction` by `scripts/comparator/generate.py`. -/

namespace AnisotropicLocalLaws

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

/-- The noise block of the original pencil, assembled from rectangular X. -/
def realNoiseMatrix {p n 𝕜 : Type*} [Zero 𝕜] (X : Matrix n p 𝕜) :
    Matrix (p ⊕ (n ⊕ n)) (p ⊕ (n ⊕ n)) 𝕜 :=
  Matrix.fromBlocks 0 (rowPair X.transpose (0 : Matrix p n 𝕜))
    (colPair X (0 : Matrix n p 𝕜)) 0

end AnisotropicLocalLaws
