import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import AnisotropicLocalLaws.LinearAlgebra.CovarianceContraction
import AnisotropicLocalLaws.LinearAlgebra.PencilNorm

/-! # Derivatives of matrix inverses and the linearization

`matrix_inverse_hasDerivAt` differentiates a matrix inverse at an invertible value.
`real_originalPencil_inverse_hasDerivAt_entry` differentiates along one real entry.
`iteratedDeriv_resolvent_chain` computes repeated derivatives of a resolvent chain.
-/


open scoped Matrix Matrix.Norms.L2Operator

namespace AnisotropicLocalLaws

theorem matrix_inverse_hasDerivAt
    {𝕜 ι : Type*} [NontriviallyNormedField 𝕜]
    [Fintype ι] [DecidableEq ι]
    [NormedAlgebra 𝕜 (Matrix ι ι ℂ)]
    {f : 𝕜 → Matrix ι ι ℂ} {f' : Matrix ι ι ℂ} {x : 𝕜}
    (hf : HasDerivAt f f' x) (hx : IsUnit (f x)) :
    HasDerivAt (fun t => (f t)⁻¹) (-(f x)⁻¹ * f' * (f x)⁻¹) x := by
  obtain ⟨u, hu⟩ := hx
  have hi := hasFDerivAt_ringInverse (𝕜 := 𝕜) u
  rw [hu] at hi
  have hc := hi.comp_hasDerivAt x hf
  simpa only [Function.comp_def, ← Matrix.nonsing_inv_eq_ringInverse,
    neg_apply, ContinuousLinearMap.mulLeftRight_apply,
    Matrix.coe_units_inv, hu, neg_mul] using hc

theorem originalPencil_hasDerivAt_spectral
    {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
    (B : Matrix p p ℂ) (A : Matrix n n ℂ) (X : Matrix n p ℂ) (z : ℂ) :
    HasDerivAt (originalPencil B A X)
      (-(physicalProjection : Matrix (p ⊕ (n ⊕ n)) _ ℂ)) z := by
  have h : HasDerivAt (fun w : ℂ =>
      Matrix.fromBlocks B 0 0 (auxiliaryBlock A) +
       Matrix.fromBlocks 0 (rowPair Xᵀ (0 : Matrix p n ℂ)) (colPair X 0) 0 -
         w • (physicalProjection : Matrix (p ⊕ (n ⊕ n)) _ ℂ))
      (0 - (1 : ℂ) • physicalProjection) z := (hasDerivAt_const z
      (Matrix.fromBlocks B 0 0 (auxiliaryBlock A) +
       Matrix.fromBlocks 0 (rowPair Xᵀ (0 : Matrix p n ℂ)) (colPair X 0) 0)).sub
    ((hasDerivAt_id z).smul_const
      (physicalProjection : Matrix (p ⊕ (n ⊕ n)) _ ℂ))
  simpa only [id_eq, one_smul, zero_sub, physicalProjection,
    originalPencil_eq_sum] using h

theorem originalPencil_inverse_hasDerivAt_spectral
    {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
    (B : Matrix p p ℂ) (A : Matrix n n ℂ) (X : Matrix n p ℂ) (z : ℂ)
    (hB : Bᴴ = B) (hA : Aᴴ = A) (hX : Xᴴ = Xᵀ) (hz : 0 < z.im) :
    HasDerivAt (fun w => (originalPencil B A X w)⁻¹)
      ((originalPencil B A X z)⁻¹ * physicalProjection *
        (originalPencil B A X z)⁻¹) z := by
  simpa only [neg_mul_neg] using matrix_inverse_hasDerivAt
    (originalPencil_hasDerivAt_spectral B A X z)
    (originalPencil_isUnit B A X z hB hA hX hz)

/-- Absolute replacement, not an increment of the selected entry. -/
def replaceRealEntry {p n : Type*} [DecidableEq p] [DecidableEq n]
    (X : Matrix n p ℝ) (i : n) (mu : p) (h : ℝ) : Matrix n p ℝ :=
  X + (h - X i mu) • Matrix.single i mu 1

theorem replaceRealEntry_at {p n : Type*} [DecidableEq p] [DecidableEq n]
    (X : Matrix n p ℝ) (i : n) (mu : p) (h : ℝ) :
    replaceRealEntry X i mu h i mu = h := by
  simp [replaceRealEntry, Matrix.single]

theorem replaceRealEntry_other {p n : Type*} [DecidableEq p] [DecidableEq n]
    (X : Matrix n p ℝ) (i j : n) (mu nu : p) (h : ℝ)
    (hne : j ≠ i ∨ nu ≠ mu) : replaceRealEntry X i mu h j nu = X j nu := by
  rcases hne with hn | hp
  · simp [replaceRealEntry, Matrix.single, Ne.symm hn]
  · simp [replaceRealEntry, Matrix.single, Ne.symm hp]

theorem replaceRealEntry_original {p n : Type*} [DecidableEq p] [DecidableEq n]
    (X : Matrix n p ℝ) (i : n) (mu : p) : replaceRealEntry X i mu (X i mu) = X := by
  simp [replaceRealEntry]

theorem originalPencil_replace_affine
    {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
    (B : Matrix p p ℝ) (A : Matrix n n ℝ) (X : Matrix n p ℝ)
    (z : ℂ) (i : n) (mu : p) (h : ℝ) :
    originalPencil (B.map Complex.ofReal) (A.map Complex.ofReal)
      ((replaceRealEntry X i mu h).map Complex.ofReal) z =
    originalPencil (B.map Complex.ofReal) (A.map Complex.ofReal)
      (X.map Complex.ofReal) z + (h - X i mu) •
        (realEntryPerturbation (𝕜 := ℂ) i mu) := by
  ext (a | a | a) (b | b | b) <;>
    simp [originalPencil, replaceRealEntry, realEntryPerturbation, rowPair, colPair,
      Matrix.single, Matrix.of_apply, Complex.real_smul, eq_comm]
  all_goals split_ifs <;> simp_all

theorem real_originalPencil_inverse_hasDerivAt_entry
    {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
    (B : Matrix p p ℝ) (A : Matrix n n ℝ) (X : Matrix n p ℝ)
    (z : ℂ) (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im)
    (i : n) (mu : p) (h : ℝ) :
    let L := fun t : ℝ => originalPencil (B.map Complex.ofReal) (A.map Complex.ofReal)
      ((replaceRealEntry X i mu t).map Complex.ofReal) z
    HasDerivAt (fun t => (L t)⁻¹)
      (-(L h)⁻¹ * realEntryPerturbation i mu * (L h)⁻¹) h := by
  dsimp only
  refine matrix_inverse_hasDerivAt (𝕜 := ℝ) ?_ ?_
  · simp_rw [originalPencil_replace_affine]
    simpa only [zero_add, one_smul, id_eq, Pi.add_apply] using
      (hasDerivAt_const h (originalPencil (B.map Complex.ofReal)
        (A.map Complex.ofReal) (X.map Complex.ofReal) z)).fun_add
        (((hasDerivAt_id h).sub_const (X i mu)).smul_const
          (realEntryPerturbation (𝕜 := ℂ) i mu))
  · exact originalPencil_isUnit _ _ _ z
      (real_symmetric_matrix_hermitian B hB) (real_symmetric_matrix_hermitian A hA)
      (real_matrix_adjoint_transpose _) hz

section OrderedCalculus
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

omit [NormedAlgebra ℝ 𝔸] in
theorem resolvent_step_alg (G W : 𝔸) (m : ℕ) :
    ((m + 1) • (G * (W * G) ^ (m + 1))) * (W * G) +
        G * (W * G) ^ m * (W * (G * W * G)) =
      (m + 1 + 1) • (G * (W * G) ^ (m + 1 + 1)) := by
  have e1 : G * (W * G) ^ (m + 1) * (W * G) = G * (W * G) ^ (m + 1 + 1) := by
    simp only [pow_succ, mul_assoc]
  have e2 : G * (W * G) ^ m * (W * (G * W * G)) = G * (W * G) ^ (m + 1 + 1) := by
    simp only [pow_succ, mul_assoc]
  rw [smul_mul_assoc, e1, e2, ← succ_nsmul]

theorem hasDerivAt_resolvent_chain {g : ℝ → 𝔸} {V : 𝔸}
    (hg : ∀ h, HasDerivAt g (-g h * V * g h) h) :
    ∀ (k : ℕ) (h : ℝ), HasDerivAt (fun t => g t * (V * g t) ^ k)
      (-((k + 1) • (g h * (V * g h) ^ (k + 1)))) h := by
  intro k
  induction k with
  | zero =>
    intro h
    simpa only [pow_zero, mul_one, zero_add, one_smul, pow_one, neg_mul, mul_assoc]
      using hg h
  | succ k ih =>
    intro h
    have hfun : (fun t => g t * (V * g t) ^ (k + 1)) =
        fun t => (g t * (V * g t) ^ k) * (V * g t) :=
      funext fun t => by simp only [pow_succ, mul_assoc]
    rw [hfun]
    have hm := (ih h).fun_mul ((hg h).const_mul V)
    convert hm using 1
    simp only [neg_mul, mul_neg, ← neg_add, resolvent_step_alg]

theorem iteratedDeriv_resolvent_chain {g : ℝ → 𝔸} {V : 𝔸}
    (hg : ∀ h, HasDerivAt g (-g h * V * g h) h) (k : ℕ) :
    iteratedDeriv k g =
      fun h => ((-1 : ℝ) ^ k * (Nat.factorial k : ℝ)) • (g h * (V * g h) ^ k) := by
  induction k with
  | zero => funext h; simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext h
    rw [((hasDerivAt_resolvent_chain hg k h).fun_const_smul
      ((-1 : ℝ) ^ k * (Nat.factorial k : ℝ))).deriv]
    rw [smul_neg, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, ← neg_smul]
    congr 1
    rw [Nat.factorial_succ]; push_cast; ring

end OrderedCalculus

/-- The physical block of the inverse linearization equals the physical resolvent. -/
theorem real_originalPencil_physical_block
    {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
    (B : Matrix p p ℝ) (A : Matrix n n ℝ) (X : Matrix n p ℝ)
    (z : ℂ) (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) :
    ((originalPencil (B.map Complex.ofReal) (A.map Complex.ofReal)
      (X.map Complex.ofReal) z)⁻¹).submatrix Sum.inl Sum.inl =
      (physicalShift (B.map Complex.ofReal) (A.map Complex.ofReal)
        (X.map Complex.ofReal) z)⁻¹ := by
  rw [originalPencil_inverse_eq _ _ _ z (real_symmetric_matrix_hermitian B hB)
    (real_symmetric_matrix_hermitian A hA) (real_matrix_adjoint_transpose X) hz]
  rfl

end AnisotropicLocalLaws
