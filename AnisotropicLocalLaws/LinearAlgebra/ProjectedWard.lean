import Mathlib.Analysis.Matrix.Spectrum
import AnisotropicLocalLaws.LinearAlgebra.InverseDifference
import AnisotropicLocalLaws.LinearAlgebra.SchurComplement

/-! # Projected Ward identities for the linearization

`physicalProjection` selects the block carrying the spectral parameter.
`originalPencil_projected_ward` gives the imaginary part in both projected Gram orders.
`real_originalPencil_projected_ward` and `real_originalPencil_schur` treat real matrix data.
-/


open scoped Matrix

namespace AnisotropicLocalLaws

/-- Only the physical block carries the spectral parameter. -/
def physicalProjection {p n 𝕜 : Type*} [DecidableEq p] [Zero 𝕜] [One 𝕜] :
    Matrix (p ⊕ (n ⊕ n)) (p ⊕ (n ⊕ n)) 𝕜 :=
  Matrix.fromBlocks 1 0 0 0

/-- The coefficient of the imaginary part follows from the pencil blocks.
The entrywise real condition on X is expressed by equality of its adjoint
and ordinary transpose; A and B are self-adjoint. -/
theorem originalPencil_skew
    {p n 𝕜 : Type*} [Fintype n] [DecidableEq p] [DecidableEq n]
    [CommRing 𝕜] [StarRing 𝕜]
    (B : Matrix p p 𝕜) (A : Matrix n n 𝕜) (X : Matrix n p 𝕜) (z : 𝕜)
    (hB : Bᴴ = B) (hA : Aᴴ = A) (hX : Xᴴ = Xᵀ) :
    (originalPencil B A X z)ᴴ - originalPencil B A X z =
      (z - star z) • (physicalProjection : Matrix (p ⊕ (n ⊕ n)) _ 𝕜) := by
  have hXt : (Xᵀ)ᴴ = X := by rw [← hX, Matrix.conjTranspose_conjTranspose]
  have hrow : (rowPair Xᵀ (0 : Matrix p n 𝕜))ᴴ = colPair X 0 := by
    ext (i | i) j
    · exact congrArg (fun M : Matrix n p 𝕜 => M i j) hXt
    · simp [Matrix.conjTranspose_apply]
  have hcol : (colPair X (0 : Matrix n p 𝕜))ᴴ = rowPair Xᵀ 0 := by
    rw [← hrow, Matrix.conjTranspose_conjTranspose]
  have hK : (auxiliaryBlock A)ᴴ = auxiliaryBlock A := by
    simp [auxiliaryBlock, Matrix.fromBlocks_conjTranspose, hA]
  have htop : (B - z • 1)ᴴ - (B - z • 1) = (z - star z) • (1 : Matrix p p 𝕜) := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hB, sub_smul]
    abel
  rw [originalPencil, Matrix.fromBlocks_conjTranspose, hrow, hcol, hK]
  simp only [sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add, physicalProjection,
    Matrix.fromBlocks_smul, smul_zero, add_neg_cancel]
  simpa only [sub_eq_add_neg] using congrArg
    (fun M : Matrix p p 𝕜 => Matrix.fromBlocks M (0 : Matrix p (n ⊕ n) 𝕜)
      (0 : Matrix (n ⊕ n) p 𝕜) (0 : Matrix (n ⊕ n) (n ⊕ n) 𝕜)) htop

/-- A two-sided physical inverse gives both projected adjoint difference identities
for the constructed inverse of the three-block pencil. -/
theorem originalPencil_projected_difference
    {p n 𝕜 : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
    [CommRing 𝕜] [StarRing 𝕜]
    (B : Matrix p p 𝕜) (A : Matrix n n 𝕜) (X : Matrix n p 𝕜) (z : 𝕜)
    (R : Matrix p p 𝕜)
    (hB : Bᴴ = B) (hA : Aᴴ = A) (hX : Xᴴ = Xᵀ)
    (hHR : physicalShift B A X z * R = 1) (hRH : R * physicalShift B A X z = 1) :
    let G := originalPencilInverse A X R
    let P : Matrix (p ⊕ (n ⊕ n)) _ 𝕜 := physicalProjection
    G - Gᴴ = (z - star z) • (G * P * Gᴴ) ∧
      G - Gᴴ = (z - star z) • (Gᴴ * P * G) := by
  obtain ⟨hLG, hGL⟩ := originalPencil_two_sided_inverse B A X z R hHR hRH
  exact projected_inverse_difference (originalPencil B A X z)
    (originalPencilInverse A X R) physicalProjection (z - star z) hGL hLG
    (originalPencil_skew B A X z hB hA hX)

/-- A Hermitian matrix shifted by a parameter in the upper half-plane is invertible. -/
theorem hermitian_upper_shift_isUnit
    {p : Type*} [Fintype p] [DecidableEq p]
    (H : Matrix p p ℂ) (z : ℂ) (hH : H.IsHermitian) (hz : 0 < z.im) :
    IsUnit (H - z • 1) := by
  have hnot : z ∉ spectrum ℂ H := by
    rw [hH.spectrum_eq_image_range]
    rintro ⟨x, _, hx⟩
    have hi := congrArg Complex.im hx
    simp only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_im] at hi
    exact (ne_of_gt hz) hi.symm
  have hu := (spectrum.notMem_iff.mp hnot).neg
  simpa only [Algebra.algebraMap_eq_smul_one, neg_sub] using hu

/-- Real-entry X and self-adjoint A,B make the physical quadratic form
self-adjoint, without a sign or rank restriction on A. -/
theorem physical_quadratic_isHermitian
    {p n : Type*} [Fintype n]
    (B : Matrix p p ℂ) (A : Matrix n n ℂ) (X : Matrix n p ℂ)
    (hB : Bᴴ = B) (hA : Aᴴ = A) (hX : Xᴴ = Xᵀ) :
    (B + Xᵀ * A * X).IsHermitian := by
  have hXt : (Xᵀ)ᴴ = X := by rw [← hX, Matrix.conjTranspose_conjTranspose]
  show (B + Xᵀ * A * X)ᴴ = B + Xᵀ * A * X
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, hB, hA, hX, hXt,
    Matrix.mul_assoc]

/-- For self-adjoint data and `Im z > 0`, the resolvent of `B + Xᵀ A X` is a two-sided inverse of
the shifted matrix. -/
theorem physicalShift_inverse_equations
    {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p]
    (B : Matrix p p ℂ) (A : Matrix n n ℂ) (X : Matrix n p ℂ) (z : ℂ)
    (hB : Bᴴ = B) (hA : Aᴴ = A) (hX : Xᴴ = Xᵀ) (hz : 0 < z.im) :
    physicalShift B A X z * (physicalShift B A X z)⁻¹ = 1 ∧
      (physicalShift B A X z)⁻¹ * physicalShift B A X z = 1 := by
  have hu : IsUnit (physicalShift B A X z) :=
    hermitian_upper_shift_isUnit (B + Xᵀ * A * X) z
      (physical_quadratic_isHermitian B A X hB hA hX) hz
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hu
  exact ⟨Matrix.mul_nonsing_inv _ hd, Matrix.nonsing_inv_mul _ hd⟩

/-- The matrix imaginary part is `(G - Gᴴ) / (2i)`. -/
noncomputable def matrixImaginaryPart {p : Type*} (G : Matrix p p ℂ) : Matrix p p ℂ :=
  (2 * Complex.I)⁻¹ • (G - Gᴴ)

/-- The imaginary part of the constructed inverse equals either projected Gram product
scaled by the imaginary part of the spectral parameter. -/
theorem originalPencil_projected_ward
    {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
    (B : Matrix p p ℂ) (A : Matrix n n ℂ) (X : Matrix n p ℂ) (z : ℂ)
    (hB : Bᴴ = B) (hA : Aᴴ = A) (hX : Xᴴ = Xᵀ) (hz : 0 < z.im) :
    let G := originalPencilInverse A X (physicalShift B A X z)⁻¹
    let P : Matrix (p ⊕ (n ⊕ n)) _ ℂ := physicalProjection
    matrixImaginaryPart G = (z.im : ℂ) • (G * P * Gᴴ) ∧
      matrixImaginaryPart G = (z.im : ℂ) • (Gᴴ * P * G) := by
  obtain ⟨hHR, hRH⟩ := physicalShift_inverse_equations B A X z hB hA hX hz
  obtain ⟨hl, hr⟩ := originalPencil_projected_difference B A X z
    (physicalShift B A X z)⁻¹ hB hA hX hHR hRH
  have hc : (2 * Complex.I)⁻¹ * (z - star z) = (z.im : ℂ) := by
    rw [mul_comm, ← div_eq_mul_inv]
    exact (Complex.im_eq_sub_conj z).symm
  constructor
  · simp only [matrixImaginaryPart, hl, smul_smul, hc]
  · simp only [matrixImaginaryPart, hr, smul_smul, hc]

/-- The constructed inverse equals the matrix inverse `⁻¹` of Mathlib. -/
theorem originalPencil_inverse_eq
    {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
    (B : Matrix p p ℂ) (A : Matrix n n ℂ) (X : Matrix n p ℂ) (z : ℂ)
    (hB : Bᴴ = B) (hA : Aᴴ = A) (hX : Xᴴ = Xᵀ) (hz : 0 < z.im) :
    (originalPencil B A X z)⁻¹ =
      originalPencilInverse A X (physicalShift B A X z)⁻¹ := by
  obtain ⟨hHR, hRH⟩ := physicalShift_inverse_equations B A X z hB hA hX hz
  exact Matrix.inv_eq_left_inv
    (originalPencil_two_sided_inverse B A X z _ hHR hRH).2

/-- For Hermitian `A` and `B`, real `X` and `Im z > 0`, the pencil is invertible. -/
theorem originalPencil_isUnit
    {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
    (B : Matrix p p ℂ) (A : Matrix n n ℂ) (X : Matrix n p ℂ) (z : ℂ)
    (hB : Bᴴ = B) (hA : Aᴴ = A) (hX : Xᴴ = Xᵀ) (hz : 0 < z.im) :
    IsUnit (originalPencil B A X z) := by
  obtain ⟨hHR, hRH⟩ := physicalShift_inverse_equations B A X z hB hA hX hz
  exact (Matrix.isUnit_iff_isUnit_det _).mpr
    (Matrix.isUnit_det_of_left_inverse
      (originalPencil_two_sided_inverse B A X z _ hHR hRH).2)

/-- Entrywise real input implies equality of adjoint and transpose. -/
theorem real_matrix_adjoint_transpose
    {p n : Type*} (X : Matrix n p ℝ) :
    (X.map Complex.ofReal)ᴴ = (X.map Complex.ofReal)ᵀ := by
  ext i j
  simp [Matrix.conjTranspose_apply]

/-- The complexification of a real symmetric matrix is Hermitian. -/
theorem real_symmetric_matrix_hermitian
    {p : Type*} (B : Matrix p p ℝ) (hB : Bᵀ = B) :
    (B.map Complex.ofReal)ᴴ = B.map Complex.ofReal := by
  rw [real_matrix_adjoint_transpose, ← Matrix.transpose_map, hB]

/-- Both projected Ward identities for the inverse linearization with real symmetric data. -/
theorem real_originalPencil_projected_ward
    {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
    (B : Matrix p p ℝ) (A : Matrix n n ℝ) (X : Matrix n p ℝ) (z : ℂ)
    (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) :
    let G := (originalPencil (B.map Complex.ofReal) (A.map Complex.ofReal)
      (X.map Complex.ofReal) z)⁻¹
    let P : Matrix (p ⊕ (n ⊕ n)) _ ℂ := physicalProjection
    matrixImaginaryPart G = (z.im : ℂ) • (G * P * Gᴴ) ∧
      matrixImaginaryPart G = (z.im : ℂ) • (Gᴴ * P * G) := by
  have hBc := real_symmetric_matrix_hermitian B hB
  have hAc := real_symmetric_matrix_hermitian A hA
  have hXc := real_matrix_adjoint_transpose X
  dsimp only
  rw [originalPencil_inverse_eq _ _ _ z hBc hAc hXc hz]
  exact originalPencil_projected_ward _ _ _ z hBc hAc hXc hz

/-- Schur factorization of the inverse linearization for real symmetric data. -/
theorem real_originalPencil_schur
    {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
    (B : Matrix p p ℝ) (A : Matrix n n ℝ) (X : Matrix n p ℝ) (z : ℂ)
    (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) :
    let Ac := A.map Complex.ofReal
    let Xc := X.map Complex.ofReal
    let Bc := B.map Complex.ofReal
    (originalPencil Bc Ac Xc z)⁻¹ =
      Matrix.fromBlocks 0 0 0 (auxiliaryBlockInverse Ac) +
        schurFactorCol Ac Xc * (physicalShift Bc Ac Xc z)⁻¹ *
          (schurFactorCol Ac Xc)ᵀ := by
  dsimp only
  rw [originalPencil_inverse_eq _ _ _ z (real_symmetric_matrix_hermitian B hB)
    (real_symmetric_matrix_hermitian A hA) (real_matrix_adjoint_transpose X) hz,
    originalPencilInverse_eq_factor, schurFactorRow_eq_transpose]
  rw [← Matrix.transpose_map, hA]

end AnisotropicLocalLaws
