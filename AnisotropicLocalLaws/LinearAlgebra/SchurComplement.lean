import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.Abel

/-! # Schur inversion without invertibility of the population matrix

`originalPencil` defines the three-block linearization of the quadratic matrix model.
`originalPencil_two_sided_inverse` constructs its inverse from a physical inverse.
`originalPencilInverse_eq_factor` expresses the construction through Schur factors.
-/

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

/-- Both products are the identity even for signed or singular A. -/
theorem auxiliaryBlock_two_sided_inverse
    {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [Ring 𝕜]
    (A : Matrix n n 𝕜) :
    auxiliaryBlock A * auxiliaryBlockInverse A = 1 ∧
      auxiliaryBlockInverse A * auxiliaryBlock A = 1 := by
  simp [auxiliaryBlock, auxiliaryBlockInverse, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_one]


/-! ### Rectangular block rows and columns -/

/-- A `p × (m₁ ⊕ m₂)` matrix `[U, V]`. -/
def rowPair {p m₁ m₂ 𝕜 : Type*} (U : Matrix p m₁ 𝕜) (V : Matrix p m₂ 𝕜) :
    Matrix p (m₁ ⊕ m₂) 𝕜 :=
  Matrix.of fun i j => Sum.elim (U i) (V i) j

/-- A `(m₁ ⊕ m₂) × q` matrix `[U; V]`. -/
def colPair {q m₁ m₂ 𝕜 : Type*} (U : Matrix m₁ q 𝕜) (V : Matrix m₂ q 𝕜) :
    Matrix (m₁ ⊕ m₂) q 𝕜 :=
  Matrix.of fun i j => Sum.elim (fun a => U a j) (fun b => V b j) i

section Pairs
variable {p q m₁ m₂ l₁ l₂ 𝕜 : Type*}

@[simp]
theorem rowPair_apply_inl (U : Matrix p m₁ 𝕜) (V : Matrix p m₂ 𝕜) (i a) :
    rowPair U V i (Sum.inl a) = U i a := rfl
@[simp]
theorem rowPair_apply_inr (U : Matrix p m₁ 𝕜) (V : Matrix p m₂ 𝕜) (i b) :
    rowPair U V i (Sum.inr b) = V i b := rfl
@[simp]
theorem colPair_apply_inl (U : Matrix m₁ q 𝕜) (V : Matrix m₂ q 𝕜) (a j) :
    colPair U V (Sum.inl a) j = U a j := rfl
@[simp]
theorem colPair_apply_inr (U : Matrix m₁ q 𝕜) (V : Matrix m₂ q 𝕜) (b j) :
    colPair U V (Sum.inr b) j = V b j := rfl

theorem neg_rowPair [Neg 𝕜] (U : Matrix p m₁ 𝕜) (V : Matrix p m₂ 𝕜) :
    -rowPair U V = rowPair (-U) (-V) := by
  ext i (j | j) <;> simp

theorem neg_colPair [Neg 𝕜] (U : Matrix m₁ q 𝕜) (V : Matrix m₂ q 𝕜) :
    -colPair U V = colPair (-U) (-V) := by
  ext (i | i) j <;> simp

theorem rowPair_mul_colPair [Fintype m₁] [Fintype m₂] [NonUnitalNonAssocSemiring 𝕜]
    (U : Matrix p m₁ 𝕜) (V : Matrix p m₂ 𝕜) (U' : Matrix m₁ q 𝕜) (V' : Matrix m₂ q 𝕜) :
    rowPair U V * colPair U' V' = U * U' + V * V' := by
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_sum_type]

theorem rowPair_mul_fromBlocks [Fintype m₁] [Fintype m₂] [NonUnitalNonAssocSemiring 𝕜]
    (U : Matrix p m₁ 𝕜) (V : Matrix p m₂ 𝕜) (a : Matrix m₁ l₁ 𝕜) (b : Matrix m₁ l₂ 𝕜)
    (c : Matrix m₂ l₁ 𝕜) (d : Matrix m₂ l₂ 𝕜) :
    rowPair U V * Matrix.fromBlocks a b c d = rowPair (U * a + V * c) (U * b + V * d) := by
  ext i (j | j) <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]

theorem fromBlocks_mul_colPair [Fintype l₁] [Fintype l₂] [NonUnitalNonAssocSemiring 𝕜]
    (a : Matrix m₁ l₁ 𝕜) (b : Matrix m₁ l₂ 𝕜) (c : Matrix m₂ l₁ 𝕜) (d : Matrix m₂ l₂ 𝕜)
    (U : Matrix l₁ q 𝕜) (V : Matrix l₂ q 𝕜) :
    Matrix.fromBlocks a b c d * colPair U V = colPair (a * U + b * V) (c * U + d * V) := by
  ext (i | i) j <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]

theorem colPair_mul [Fintype q] [NonUnitalNonAssocSemiring 𝕜]
    (U : Matrix m₁ q 𝕜) (V : Matrix m₂ q 𝕜) (R : Matrix q p 𝕜) :
    colPair U V * R = colPair (U * R) (V * R) := by
  ext (i | i) j <;> simp [Matrix.mul_apply]

theorem colPair_mul_rowPair [Fintype q] [NonUnitalNonAssocSemiring 𝕜]
    (U : Matrix m₁ q 𝕜) (V : Matrix m₂ q 𝕜) (U' : Matrix q l₁ 𝕜) (V' : Matrix q l₂ 𝕜) :
    colPair U V * rowPair U' V' =
      Matrix.fromBlocks (U * U') (U * V') (V * U') (V * V') := by
  ext (i | i) (j | j) <;> simp [Matrix.mul_apply]

end Pairs

/-! ### Schur inverse identities -/

/-- Noncommutative block inverse. Only two-sided inverse equations for the lower
corner and for the Schur complement are used; no `Invertible` instances. -/
theorem fromBlocks_two_sided_inverse_of_schur
    {m k 𝕜 : Type*} [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k] [Ring 𝕜]
    (P : Matrix m m 𝕜) (Q : Matrix m k 𝕜) (C : Matrix k m 𝕜) (K Ki : Matrix k k 𝕜)
    (S T : Matrix m m 𝕜)
    (hKKi : K * Ki = 1) (hKiK : Ki * K = 1)
    (hS : P - Q * Ki * C = S) (hST : S * T = 1) (hTS : T * S = 1) :
    Matrix.fromBlocks P Q C K *
        Matrix.fromBlocks T (-(T * (Q * Ki))) (-(Ki * C * T))
          (Ki + Ki * C * T * (Q * Ki)) = 1 ∧
      Matrix.fromBlocks T (-(T * (Q * Ki))) (-(Ki * C * T))
          (Ki + Ki * C * T * (Q * Ki)) * Matrix.fromBlocks P Q C K = 1 := by
  subst hS
  constructor
  · rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    refine Matrix.fromBlocks_inj.mpr ⟨?_, ?_, ?_, ?_⟩
    · calc _ = (P - Q * Ki * C) * T := by
            simp only [Matrix.mul_neg,
              Matrix.sub_mul, Matrix.mul_assoc]
            abel
        _ = 1 := hST
    · calc _ = Q * Ki - (P - Q * Ki * C) * T * (Q * Ki) := by
            simp only [Matrix.mul_neg, Matrix.mul_add,
              Matrix.sub_mul, Matrix.mul_assoc]
            abel
        _ = 0 := by rw [hST, Matrix.one_mul, sub_self]
    · calc _ = C * T - K * Ki * (C * T) := by
            simp only [Matrix.mul_neg,
              Matrix.mul_assoc]
            abel
        _ = 0 := by rw [hKKi, Matrix.one_mul, sub_self]
    · calc _ = K * Ki + K * Ki * (C * T * (Q * Ki)) - C * T * (Q * Ki) := by
            simp only [Matrix.mul_neg, Matrix.mul_add,
              Matrix.mul_assoc]
            abel
        _ = 1 := by rw [hKKi, Matrix.one_mul, add_sub_cancel_right]
  · rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    refine Matrix.fromBlocks_inj.mpr ⟨?_, ?_, ?_, ?_⟩
    · calc _ = T * (P - Q * Ki * C) := by
            simp only [Matrix.neg_mul,
              Matrix.mul_sub, Matrix.mul_assoc]
            abel
        _ = 1 := hTS
    · calc _ = T * Q - T * Q * (Ki * K) := by
            simp only [Matrix.neg_mul,
              Matrix.mul_assoc]
            abel
        _ = 0 := by rw [hKiK, Matrix.mul_one, sub_self]
    · calc _ = Ki * C - Ki * C * (T * (P - Q * Ki * C)) := by
            simp only [Matrix.neg_mul, Matrix.add_mul,
              Matrix.mul_sub, Matrix.mul_assoc]
            abel
        _ = 0 := by rw [hTS, Matrix.mul_one, sub_self]
    · calc _ = Ki * K + Ki * C * T * Q * (Ki * K) - Ki * C * T * Q := by
            simp only [Matrix.neg_mul, Matrix.add_mul,
              Matrix.mul_assoc]
            abel
        _ = 1 := by rw [hKiK, Matrix.mul_one, add_sub_cancel_right]

/-- Factor form: with `Q * Ki = -Y` and `Ki * C = -Z`, the inverse is
`[T, T Y; Z T, Ki + Z T Y]`. -/
theorem fromBlocks_two_sided_inverse_of_schur_factors
    {m k 𝕜 : Type*} [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k] [Ring 𝕜]
    (P : Matrix m m 𝕜) (Q : Matrix m k 𝕜) (C : Matrix k m 𝕜) (K Ki : Matrix k k 𝕜)
    (S T : Matrix m m 𝕜) (Y : Matrix m k 𝕜) (Z : Matrix k m 𝕜)
    (hKKi : K * Ki = 1) (hKiK : Ki * K = 1)
    (hS : P - Q * Ki * C = S) (hST : S * T = 1) (hTS : T * S = 1)
    (hY : Q * Ki = -Y) (hZ : Ki * C = -Z) :
    Matrix.fromBlocks P Q C K * Matrix.fromBlocks T (T * Y) (Z * T) (Ki + Z * T * Y) = 1 ∧
      Matrix.fromBlocks T (T * Y) (Z * T) (Ki + Z * T * Y) * Matrix.fromBlocks P Q C K = 1 := by
  have h := fromBlocks_two_sided_inverse_of_schur P Q C K Ki S T hKKi hKiK hS hST hTS
  rw [hY, hZ] at h
  simpa only [Matrix.mul_neg, Matrix.neg_mul, neg_neg] using h

/-- The block candidate equals `diag(0, Ki) + [1; Z] T [1, Y]`. -/
theorem fromBlocks_schur_candidate_eq_factor
    {m k 𝕜 : Type*} [Fintype m] [DecidableEq m] [Ring 𝕜]
    (T : Matrix m m 𝕜) (Y : Matrix m k 𝕜) (Z : Matrix k m 𝕜) (Ki : Matrix k k 𝕜) :
    Matrix.fromBlocks T (T * Y) (Z * T) (Ki + Z * T * Y) =
      Matrix.fromBlocks 0 0 0 Ki +
        colPair (1 : Matrix m m 𝕜) Z * T * rowPair (1 : Matrix m m 𝕜) Y := by
  rw [colPair_mul, colPair_mul_rowPair, Matrix.fromBlocks_add]
  simp only [Matrix.one_mul, Matrix.mul_one, zero_add]

/-! ### The three-block linearization -/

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

/-- Explicit candidate for `𝒢`, built from a physical inverse `R`. -/
def originalPencilInverse {p n 𝕜 : Type*} [Fintype p] [Fintype n] [DecidableEq n] [Ring 𝕜]
    (A : Matrix n n 𝕜) (X : Matrix n p 𝕜) (R : Matrix p p 𝕜) :
    Matrix (p ⊕ (n ⊕ n)) (p ⊕ (n ⊕ n)) 𝕜 :=
  Matrix.fromBlocks R (R * rowPair (Xᵀ * A) (-Xᵀ)) (colPair (A * X) (-X) * R)
    (auxiliaryBlockInverse A + colPair (A * X) (-X) * R * rowPair (Xᵀ * A) (-Xᵀ))

/-- `F_X = [I; A X; -X]`. -/
def schurFactorCol {p n 𝕜 : Type*} [Fintype n] [DecidableEq p] [Ring 𝕜]
    (A : Matrix n n 𝕜) (X : Matrix n p 𝕜) : Matrix (p ⊕ (n ⊕ n)) p 𝕜 :=
  colPair (1 : Matrix p p 𝕜) (colPair (A * X) (-X))

/-- `[I, Xᵀ A, -Xᵀ]`; equals `F_Xᵀ` when `A` is symmetric. -/
def schurFactorRow {p n 𝕜 : Type*} [Fintype n] [DecidableEq p] [Ring 𝕜]
    (A : Matrix n n 𝕜) (X : Matrix n p 𝕜) : Matrix p (p ⊕ (n ⊕ n)) 𝕜 :=
  rowPair (1 : Matrix p p 𝕜) (rowPair (Xᵀ * A) (-Xᵀ))

/-- The pencil is the deterministic block plus the noise block minus the spectral shift. -/
theorem originalPencil_eq_sum
    {p n 𝕜 : Type*} [Fintype n] [DecidableEq p] [DecidableEq n] [Ring 𝕜]
    (B : Matrix p p 𝕜) (A : Matrix n n 𝕜) (X : Matrix n p 𝕜) (z : 𝕜) :
    Matrix.fromBlocks B 0 0 (auxiliaryBlock A) +
        Matrix.fromBlocks 0 (rowPair Xᵀ (0 : Matrix p n 𝕜)) (colPair X (0 : Matrix n p 𝕜)) 0 -
        z • Matrix.fromBlocks (1 : Matrix p p 𝕜) 0 0 (0 : Matrix (n ⊕ n) (n ⊕ n) 𝕜) =
      originalPencil B A X z := by
  simp only [originalPencil, sub_eq_add_neg, Matrix.fromBlocks_smul, Matrix.fromBlocks_neg,
    Matrix.fromBlocks_add, smul_zero, neg_zero, add_zero, zero_add]

/-- Main theorem: both products are `1`, from the physical Schur-complement inverse
equations only. `A` may be signed or singular; `X` is rectangular. -/
theorem originalPencil_two_sided_inverse
    {p n 𝕜 : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n] [Ring 𝕜]
    (B : Matrix p p 𝕜) (A : Matrix n n 𝕜) (X : Matrix n p 𝕜) (z : 𝕜) (R : Matrix p p 𝕜)
    (hHR : physicalShift B A X z * R = 1) (hRH : R * physicalShift B A X z = 1) :
    originalPencil B A X z * originalPencilInverse A X R = 1 ∧
      originalPencilInverse A X R * originalPencil B A X z = 1 := by
  obtain ⟨hKKi, hKiK⟩ := auxiliaryBlock_two_sided_inverse A
  have hY : rowPair Xᵀ (0 : Matrix p n 𝕜) * auxiliaryBlockInverse A =
      -rowPair (Xᵀ * A) (-Xᵀ) := by
    rw [auxiliaryBlockInverse, rowPair_mul_fromBlocks, neg_rowPair]
    simp
  have hZ : auxiliaryBlockInverse A * colPair X (0 : Matrix n p 𝕜) =
      -colPair (A * X) (-X) := by
    rw [auxiliaryBlockInverse, fromBlocks_mul_colPair, neg_colPair]
    simp
  have hS : B - z • 1 - rowPair Xᵀ (0 : Matrix p n 𝕜) * auxiliaryBlockInverse A *
      colPair X (0 : Matrix n p 𝕜) = physicalShift B A X z := by
    rw [hY, Matrix.neg_mul, rowPair_mul_colPair, physicalShift]
    simp only [Matrix.mul_zero, add_zero, sub_neg_eq_add]
    exact sub_add_eq_add_sub _ _ _
  exact fromBlocks_two_sided_inverse_of_schur_factors (B - z • 1)
    (rowPair Xᵀ (0 : Matrix p n 𝕜)) (colPair X (0 : Matrix n p 𝕜)) (auxiliaryBlock A)
    (auxiliaryBlockInverse A) (physicalShift B A X z) R
    (rowPair (Xᵀ * A) (-Xᵀ)) (colPair (A * X) (-X)) hKKi hKiK hS hHR hRH hY hZ

/-- The inverse construction is the auxiliary inverse plus the factored physical inverse. -/
theorem originalPencilInverse_eq_factor
    {p n 𝕜 : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n] [Ring 𝕜]
    (A : Matrix n n 𝕜) (X : Matrix n p 𝕜) (R : Matrix p p 𝕜) :
    originalPencilInverse A X R =
      Matrix.fromBlocks 0 0 0 (auxiliaryBlockInverse A) +
        schurFactorCol A X * R * schurFactorRow A X :=
  fromBlocks_schur_candidate_eq_factor R (rowPair (Xᵀ * A) (-Xᵀ)) (colPair (A * X) (-X))
    (auxiliaryBlockInverse A)

/-- For symmetric `A`, the row factor is the transpose of the column factor. -/
theorem schurFactorRow_eq_transpose
    {p n 𝕜 : Type*} [Fintype n] [DecidableEq p] [CommRing 𝕜]
    (A : Matrix n n 𝕜) (X : Matrix n p 𝕜) (hA : Aᵀ = A) :
    schurFactorRow A X = (schurFactorCol A X)ᵀ := by
  have hAX : Xᵀ * A = (A * X)ᵀ := by rw [Matrix.transpose_mul, hA]
  ext i (j | j | j)
  · show (1 : Matrix p p 𝕜) i j = (1 : Matrix p p 𝕜) j i
    rw [← Matrix.transpose_apply (1 : Matrix p p 𝕜) i j, Matrix.transpose_one]
  · show (Xᵀ * A) i j = (A * X) j i
    rw [hAX]; rfl
  · show (-Xᵀ) i j = (-X) j i
    rfl


end AnisotropicLocalLaws
