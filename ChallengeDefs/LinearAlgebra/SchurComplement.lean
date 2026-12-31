import Mathlib

/-! Definitions copied from `AnisotropicLocalLaws.LinearAlgebra.SchurComplement` by `scripts/comparator/generate.py`. -/

open scoped Matrix

namespace AnisotropicLocalLaws

/-- The lower two-by-two block of the three-block pencil. -/
def auxiliaryBlock {n 𝕜 : Type*} [DecidableEq n] [Zero 𝕜] [One 𝕜]
    (A : Matrix n n 𝕜) : Matrix (n ⊕ n) (n ⊕ n) 𝕜 :=
  Matrix.fromBlocks 0 1 1 A

/-- Candidate inverse derived from the auxiliary equations, without A inverse. -/
def auxiliaryBlockInverse {n 𝕜 : Type*} [DecidableEq n] [Neg 𝕜] [Zero 𝕜] [One 𝕜]
    (A : Matrix n n 𝕜) : Matrix (n ⊕ n) (n ⊕ n) 𝕜 :=
  Matrix.fromBlocks (-A) 1 1 0

/-- A `p × (m₁ ⊕ m₂)` matrix `[U, V]`. -/
def rowPair {p m₁ m₂ 𝕜 : Type*} (U : Matrix p m₁ 𝕜) (V : Matrix p m₂ 𝕜) :
    Matrix p (m₁ ⊕ m₂) 𝕜 :=
  Matrix.of fun i j => Sum.elim (U i) (V i) j

/-- A `(m₁ ⊕ m₂) × q` matrix `[U; V]`. -/
def colPair {q m₁ m₂ 𝕜 : Type*} (U : Matrix m₁ q 𝕜) (V : Matrix m₂ q 𝕜) :
    Matrix (m₁ ⊕ m₂) q 𝕜 :=
  Matrix.of fun i j => Sum.elim (fun a => U a j) (fun b => V b j) i

/-- `L(z) = [[B - z, Xᵀ, 0], [X, 0, I], [0, I, A]]`. -/
def originalPencil {p n 𝕜 : Type*} [Fintype n] [DecidableEq p] [DecidableEq n] [Ring 𝕜]
    (B : Matrix p p 𝕜) (A : Matrix n n 𝕜) (X : Matrix n p 𝕜) (z : 𝕜) :
    Matrix (p ⊕ (n ⊕ n)) (p ⊕ (n ⊕ n)) 𝕜 :=
  Matrix.fromBlocks (B - z • 1) (rowPair Xᵀ (0 : Matrix p n 𝕜))
    (colPair X (0 : Matrix n p 𝕜)) (auxiliaryBlock A)

/-- The physical shift `H - z = B + Xᵀ A X - z`. -/
def physicalShift {p n 𝕜 : Type*} [Fintype n] [DecidableEq p] [Ring 𝕜]
    (B : Matrix p p 𝕜) (A : Matrix n n 𝕜) (X : Matrix n p 𝕜) (z : 𝕜) : Matrix p p 𝕜 :=
  B + Xᵀ * A * X - z • 1

/-- `F_X = [I; A X; -X]`. -/
def schurFactorCol {p n 𝕜 : Type*} [Fintype n] [DecidableEq p] [Ring 𝕜]
    (A : Matrix n n 𝕜) (X : Matrix n p 𝕜) : Matrix (p ⊕ (n ⊕ n)) p 𝕜 :=
  colPair (1 : Matrix p p 𝕜) (colPair (A * X) (-X))

end AnisotropicLocalLaws
