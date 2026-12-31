import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.Linarith
import AnisotropicLocalLaws.LinearAlgebra.ProjectedWard

/-! # Vector energy and projected resolvent bounds

`vectorEnergy` is the squared Euclidean norm of a coordinate vector.
`originalPencil_lower_energy` controls full energy using the physical block and forcing.
`originalPencil_full_energy` bounds inverse and adjoint energies through their imaginary part.
-/


open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

/-- Squared Euclidean energy, not the default norm on a function space. -/
noncomputable def vectorEnergy {ι : Type*} [Fintype ι] (v : ι → ℂ) : ℝ :=
  ∑ i, ‖v i‖ ^ 2

theorem vectorEnergy_nonneg {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    0 ≤ vectorEnergy v := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem vectorEnergy_eq_norm_sq {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    vectorEnergy v = ‖(EuclideanSpace.equiv ι ℂ).symm v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  rfl

theorem vectorEnergy_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v : ι ⊕ κ → ℂ) :
    vectorEnergy v = vectorEnergy (v ∘ Sum.inl) + vectorEnergy (v ∘ Sum.inr) := by
  simp [vectorEnergy, Fintype.sum_sum_type]

theorem vectorEnergy_sub_le {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    vectorEnergy (u - v) ≤ 2 * vectorEnergy u + 2 * vectorEnergy v := by
  have h (i : ι) : ‖u i - v i‖ ^ 2 ≤ 2 * ‖u i‖ ^ 2 + 2 * ‖v i‖ ^ 2 := by
    have ht := norm_sub_le (u i) (v i)
    have hn := norm_nonneg (u i - v i)
    nlinarith [sq_nonneg (‖u i‖ - ‖v i‖)]
  simpa [vectorEnergy, Finset.sum_add_distrib, ← Finset.mul_sum] using
    Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => h i)

theorem vectorEnergy_three_le {ι : Type*} [Fintype ι] (u v w : ι → ℂ) :
    vectorEnergy (u - v + w) ≤ 3 * (vectorEnergy u + vectorEnergy v + vectorEnergy w) := by
  have h (i : ι) : ‖u i - v i + w i‖ ^ 2 ≤
      3 * (‖u i‖ ^ 2 + ‖v i‖ ^ 2 + ‖w i‖ ^ 2) := by
    have ht := (norm_add_le (u i - v i) (w i)).trans
      (add_le_add (norm_sub_le (u i) (v i)) (le_refl ‖w i‖))
    have hn := norm_nonneg (u i - v i + w i)
    nlinarith [sq_nonneg (‖u i‖ - ‖v i‖), sq_nonneg (‖u i‖ - ‖w i‖),
      sq_nonneg (‖v i‖ - ‖w i‖)]
  simpa [vectorEnergy, Finset.sum_add_distrib, ← Finset.mul_sum] using
    Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => h i)

/-- The bridge from the induced operator norm to squared coordinate sums. -/
theorem vectorEnergy_mulVec_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ]
    (A : Matrix ι κ ℂ) (v : κ → ℂ) (K : ℝ) (hK : 0 ≤ K) (hA : ‖A‖ ≤ K) :
    vectorEnergy (A *ᵥ v) ≤ K ^ 2 * vectorEnergy v := by
  let x := (EuclideanSpace.equiv κ ℂ).symm v
  have h := (Matrix.l2_opNorm_mulVec A x).trans
    (mul_le_mul_of_nonneg_right hA (norm_nonneg x))
  rw [vectorEnergy_eq_norm_sq, vectorEnergy_eq_norm_sq]
  have hn := norm_nonneg ((EuclideanSpace.equiv ι ℂ).symm (A *ᵥ v))
  change ‖(EuclideanSpace.equiv ι ℂ).symm (A *ᵥ v)‖ ≤ K * ‖x‖ at h
  have hkx : 0 ≤ K * ‖x‖ := mul_nonneg hK (norm_nonneg _)
  nlinarith

/-- The lower pencil rows; no inverse, symmetry or positivity is assumed. -/
theorem originalPencil_lower_rows
    {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
    (B : Matrix p p ℂ) (A : Matrix n n ℂ) (X : Matrix n p ℂ) (z : ℂ)
    (r : p ⊕ (n ⊕ n) → ℂ) :
    (fun i => (originalPencil B A X z *ᵥ r) (Sum.inr (Sum.inl i))) =
      X *ᵥ (r ∘ Sum.inl) + (fun i => r (Sum.inr (Sum.inr i))) ∧
    (fun i => (originalPencil B A X z *ᵥ r) (Sum.inr (Sum.inr i))) =
      (fun i => r (Sum.inr (Sum.inl i))) + A *ᵥ (fun i => r (Sum.inr (Sum.inr i))) := by
  constructor <;> ext i <;>
    simp [originalPencil, colPair, auxiliaryBlock, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Function.comp_def, Matrix.one_apply]

/-- Recover both lower components from the pencil equation. -/
theorem originalPencil_lower_recovery
    {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
    (B : Matrix p p ℂ) (A : Matrix n n ℂ) (X : Matrix n p ℂ) (z : ℂ)
    (r v : p ⊕ (n ⊕ n) → ℂ) (h : originalPencil B A X z *ᵥ r = v) :
    (fun i => r (Sum.inr (Sum.inr i))) =
      (fun i => v (Sum.inr (Sum.inl i))) - X *ᵥ (r ∘ Sum.inl) ∧
    (fun i => r (Sum.inr (Sum.inl i))) =
      (fun i => v (Sum.inr (Sum.inr i))) -
      A *ᵥ (fun i => v (Sum.inr (Sum.inl i))) + A *ᵥ (X *ᵥ (r ∘ Sum.inl)) := by
  obtain ⟨h1,h2⟩ := originalPencil_lower_rows B A X z r
  rw [h] at h1 h2
  have hr2 : (fun i => r (Sum.inr (Sum.inr i))) =
      (fun i => v (Sum.inr (Sum.inl i))) - X *ᵥ (r ∘ Sum.inl) := by
    apply eq_sub_iff_add_eq.mpr
    rw [add_comm]
    exact h1.symm
  refine ⟨hr2, ?_⟩
  have hr1 := eq_sub_iff_add_eq.mpr h2.symm
  rw [hr1, hr2, Matrix.mulVec_sub]
  abel

/-- Full energy from the pencil equation and induced operator bounds.
This estimate does not require symmetry, invertibility, or a spectral domain. -/
theorem originalPencil_lower_energy
    {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
    (B : Matrix p p ℂ) (A : Matrix n n ℂ) (X : Matrix n p ℂ) (z : ℂ)
    (r v : p ⊕ (n ⊕ n) → ℂ) (h : originalPencil B A X z *ᵥ r = v)
    (K : ℝ) (hK : 0 ≤ K) (hA : ‖A‖ ≤ K) (hX : ‖X‖ ≤ K) :
    vectorEnergy r ≤ (3 + 3*K^2 + 3*K^4) *
      (vectorEnergy (r ∘ Sum.inl) + vectorEnergy v) := by
  let r0 := r ∘ Sum.inl
  let r1 := fun i => r (Sum.inr (Sum.inl i))
  let r2 := fun i => r (Sum.inr (Sum.inr i))
  let v1 := fun i => v (Sum.inr (Sum.inl i))
  let v2 := fun i => v (Sum.inr (Sum.inr i))
  obtain ⟨hr2,hr1⟩ := originalPencil_lower_recovery B A X z r v h
  have hbX := vectorEnergy_mulVec_le X r0 K hK hX
  have hbA := vectorEnergy_mulVec_le A v1 K hK hA
  have hbAX : vectorEnergy (A *ᵥ (X *ᵥ r0)) ≤ K^4 * vectorEnergy r0 := by
    calc
      _ ≤ K^2 * vectorEnergy (X *ᵥ r0) := vectorEnergy_mulVec_le A _ K hK hA
      _ ≤ K^2 * (K^2 * vectorEnergy r0) := mul_le_mul_of_nonneg_left hbX (sq_nonneg K)
      _ = _ := by ring
  have hb2 : vectorEnergy r2 ≤ 2 * vectorEnergy v1 + 2*K^2 * vectorEnergy r0 := by
    have hh := vectorEnergy_sub_le v1 (X *ᵥ r0)
    change r2 = v1 - X *ᵥ r0 at hr2
    rw [← hr2] at hh
    nlinarith
  have hb1 : vectorEnergy r1 ≤ 3 * vectorEnergy v2 +
      3*K^2 * vectorEnergy v1 + 3*K^4 * vectorEnergy r0 := by
    have hh := vectorEnergy_three_le v2 (A *ᵥ v1) (A *ᵥ (X *ᵥ r0))
    change r1 = v2 - A *ᵥ v1 + A *ᵥ (X *ᵥ r0) at hr1
    rw [← hr1] at hh
    nlinarith
  have hs : vectorEnergy r = vectorEnergy r0 + vectorEnergy r1 + vectorEnergy r2 := by
    rw [vectorEnergy_sum r, vectorEnergy_sum (r ∘ Sum.inr)]
    simp only [r0,r1,r2,Function.comp_def]
    ring
  have hv : vectorEnergy v1 + vectorEnergy v2 ≤ vectorEnergy v := by
    rw [vectorEnergy_sum v, vectorEnergy_sum (v ∘ Sum.inr)]
    have hn := vectorEnergy_nonneg (v ∘ Sum.inl)
    change vectorEnergy v1 + vectorEnergy v2 ≤
      vectorEnergy (v ∘ Sum.inl) + (vectorEnergy v1 + vectorEnergy v2)
    linarith
  have h0 := vectorEnergy_nonneg r0
  have h1 := vectorEnergy_nonneg v1
  have h2 := vectorEnergy_nonneg v2
  have hc : 0 ≤ 3 + 3*K^2 + 3*K^4 := by positivity
  have hc0 : 1 + 2*K^2 + 3*K^4 ≤ 3 + 3*K^2 + 3*K^4 := by nlinarith [sq_nonneg K]
  have hc1 : 2 + 3*K^2 ≤ 3 + 3*K^2 + 3*K^4 := by nlinarith [sq_nonneg (K^2)]
  have hc2 : 3 ≤ 3 + 3*K^2 + 3*K^4 := by nlinarith [sq_nonneg K, sq_nonneg (K^2)]
  have hh0 := mul_le_mul_of_nonneg_right hc0 h0
  have hh1 := mul_le_mul_of_nonneg_right hc1 h1
  have hh2 := mul_le_mul_of_nonneg_right hc2 h2
  have hhv := mul_le_mul_of_nonneg_left hv hc
  change vectorEnergy r ≤ (3 + 3*K^2 + 3*K^4) * (vectorEnergy r0 + vectorEnergy v)
  nlinarith

/-- The physical projection quadratic form is exactly its coordinate energy. -/
theorem physicalProjection_quadratic
    {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p]
    (v : p ⊕ (n ⊕ n) → ℂ) :
    star v ⬝ᵥ ((physicalProjection : Matrix (p ⊕ (n ⊕ n)) _ ℂ) *ᵥ v) =
      (vectorEnergy (v ∘ Sum.inl) : ℂ) := by
  simp [physicalProjection, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Matrix.one_apply, vectorEnergy, Complex.conj_mul']

/-- Scalar contraction preserves the adjoint order in projected Ward. -/
theorem projected_gram_quadratic
    {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p]
    (M : Matrix (p ⊕ (n ⊕ n)) (p ⊕ (n ⊕ n)) ℂ)
    (v : p ⊕ (n ⊕ n) → ℂ) :
    star v ⬝ᵥ ((Mᴴ * physicalProjection * M) *ᵥ v) =
      (vectorEnergy ((M *ᵥ v) ∘ Sum.inl) : ℂ) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_conjTranspose, star_star]
  exact physicalProjection_quadratic (M *ᵥ v)

theorem adjoint_quadratic_conjugate
    {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) (v : ι → ℂ) :
    star v ⬝ᵥ (Mᴴ *ᵥ v) = star (star v ⬝ᵥ (M *ᵥ v)) := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
  exact Matrix.star_dotProduct (M *ᵥ v) v

/-- Contracting the matrix imaginary part gives the scalar imaginary part. -/
theorem imaginaryPart_quadratic
    {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) (v : ι → ℂ) :
    star v ⬝ᵥ (matrixImaginaryPart M *ᵥ v) =
      ((star v ⬝ᵥ (M *ᵥ v)).im : ℂ) := by
  rw [matrixImaginaryPart, Matrix.smul_mulVec, dotProduct_smul, Matrix.sub_mulVec,
    dotProduct_sub, adjoint_quadratic_conjugate]
  change (2 * Complex.I)⁻¹ * _ = _
  rw [mul_comm, ← div_eq_mul_inv]
  exact (Complex.im_eq_sub_conj _).symm

/-- The two scalar projected energies follow from the two matrix identities. -/
theorem projected_ward_scalar_energies
    {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p]
    (M : Matrix (p ⊕ (n ⊕ n)) (p ⊕ (n ⊕ n)) ℂ)
    (v : p ⊕ (n ⊕ n) → ℂ) (eta : ℝ)
    (h1 : matrixImaginaryPart M = (eta : ℂ) • (Mᴴ * physicalProjection * M))
    (h2 : matrixImaginaryPart M = (eta : ℂ) • (M * physicalProjection * Mᴴ)) :
    (star v ⬝ᵥ (M *ᵥ v)).im = eta * vectorEnergy ((M *ᵥ v) ∘ Sum.inl) ∧
    (star v ⬝ᵥ (M *ᵥ v)).im = eta * vectorEnergy ((Mᴴ *ᵥ v) ∘ Sum.inl) := by
  have go (T : Matrix (p ⊕ (n ⊕ n)) (p ⊕ (n ⊕ n)) ℂ)
      (h : matrixImaginaryPart M = (eta : ℂ) • (Tᴴ * physicalProjection * T)) :
      (star v ⬝ᵥ (M *ᵥ v)).im = eta * vectorEnergy ((T *ᵥ v) ∘ Sum.inl) := by
    have hh := congrArg (fun Q => star v ⬝ᵥ (Q *ᵥ v)) h
    rw [imaginaryPart_quadratic, Matrix.smul_mulVec, dotProduct_smul,
      projected_gram_quadratic] at hh
    simp only [smul_eq_mul] at hh
    exact_mod_cast hh
  exact ⟨go M h1, go Mᴴ (by simpa only [Matrix.conjTranspose_conjTranspose] using h2)⟩

/-- Adjointing the real-entry pencil conjugates only its spectral parameter. -/
theorem originalPencil_adjoint
    {p n : Type*} [Fintype n] [DecidableEq p] [DecidableEq n]
    (B : Matrix p p ℂ) (A : Matrix n n ℂ) (X : Matrix n p ℂ) (z : ℂ)
    (hB : Bᴴ = B) (hA : Aᴴ = A) (hX : Xᴴ = Xᵀ) :
    (originalPencil B A X z)ᴴ = originalPencil B A X (star z) := by
  have hs : originalPencil B A X (star z) = originalPencil B A X z +
      (z - star z) • (physicalProjection : Matrix (p ⊕ (n ⊕ n)) _ ℂ) := by
    simp only [originalPencil, physicalProjection, Matrix.fromBlocks_smul,
      Matrix.fromBlocks_add, smul_zero, add_zero]
    congr 1
    rw [sub_smul]
    abel
  have h := originalPencil_skew B A X z hB hA hX
  rw [hs]
  exact sub_eq_iff_eq_add.mp h |>.trans (add_comm _ _)

/-- The inverse and adjoint energies are bounded with coefficient `3 + 3*K^2 + 3*K^4`. -/
theorem originalPencil_full_energy
    {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
    (B : Matrix p p ℂ) (A : Matrix n n ℂ) (X : Matrix n p ℂ) (z : ℂ)
    (hB : Bᴴ = B) (hA : Aᴴ = A) (hX : Xᴴ = Xᵀ) (hz : 0 < z.im)
    (v : p ⊕ (n ⊕ n) → ℂ) (K : ℝ) (hAK : ‖A‖ ≤ K) (hXK : ‖X‖ ≤ K) :
    let G := (originalPencil B A X z)⁻¹
    max (vectorEnergy (G *ᵥ v)) (vectorEnergy (Gᴴ *ᵥ v)) ≤
      (3 + 3*K^2 + 3*K^4) * ((star v ⬝ᵥ (G *ᵥ v)).im / z.im + vectorEnergy v) := by
  let L := originalPencil B A X z
  let G := L⁻¹
  have hu := originalPencil_isUnit B A X z hB hA hX hz
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hLG : L * G = 1 := Matrix.mul_nonsing_inv _ hd
  have hGL : G * L = 1 := Matrix.nonsing_inv_mul _ hd
  have hK : 0 ≤ K := (norm_nonneg A).trans hAK
  have hv : L *ᵥ (G *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, hLG, Matrix.one_mulVec]
  have hva : originalPencil B A X (star z) *ᵥ (Gᴴ *ᵥ v) = v := by
    rw [← originalPencil_adjoint B A X z hB hA hX, Matrix.mulVec_mulVec]
    change (Lᴴ * Gᴴ) *ᵥ v = v
    rw [← Matrix.conjTranspose_mul, hGL, Matrix.conjTranspose_one, Matrix.one_mulVec]
  have he := originalPencil_lower_energy B A X z (G *ᵥ v) v hv K hK hAK hXK
  have hea := originalPencil_lower_energy B A X (star z) (Gᴴ *ᵥ v) v hva K hK hAK hXK
  have hw : matrixImaginaryPart G = (z.im : ℂ) • (G * physicalProjection * Gᴴ) ∧
      matrixImaginaryPart G = (z.im : ℂ) • (Gᴴ * physicalProjection * G) := by
    dsimp [G,L]
    rw [originalPencil_inverse_eq B A X z hB hA hX hz]
    exact originalPencil_projected_ward B A X z hB hA hX hz
  obtain ⟨hs,hsa⟩ := projected_ward_scalar_energies G v z.im hw.2 hw.1
  have he0 : vectorEnergy ((G *ᵥ v) ∘ Sum.inl) = (star v ⬝ᵥ (G *ᵥ v)).im / z.im := by
    apply (eq_div_iff (ne_of_gt hz)).mpr
    nlinarith
  have hea0 : vectorEnergy ((Gᴴ *ᵥ v) ∘ Sum.inl) = (star v ⬝ᵥ (G *ᵥ v)).im / z.im := by
    apply (eq_div_iff (ne_of_gt hz)).mpr
    nlinarith
  rw [he0] at he
  rw [hea0] at hea
  exact max_le he hea

end AnisotropicLocalLaws
