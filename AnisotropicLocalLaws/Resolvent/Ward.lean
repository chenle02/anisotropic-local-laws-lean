import AnisotropicLocalLaws.LinearAlgebra.ProjectedDiagonal
import AnisotropicLocalLaws.Resolvent.Identities

/-! # Projected Ward identities and resolvent derivative words

`J_block` expresses the linearized resolvent through the physical resolvent.
`ward_identity` and `ward_general` give projected identities and full energy bounds.
`J_iteratedDeriv` computes all entry derivatives as ordered resolvent words.
-/


open scoped Matrix Matrix.Norms.L2Operator BigOperators ComplexOrder

namespace AnisotropicLocalLaws

variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]

/-- A real vector seen as a complex one. -/
abbrev rv {k : Type*} (u : k → ℝ) : k → ℂ := fun a => (u a : ℂ)

theorem star_rv {k : Type*} (u : k → ℝ) : star (rv u) = rv u := by
  ext a; simp [rv]

/-! ### Euclidean energy bounds -/

theorem vectorEnergy_add_le {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    vectorEnergy (u + v) ≤ 2 * vectorEnergy u + 2 * vectorEnergy v := by
  have h := vectorEnergy_sub_le u (-v)
  have e : vectorEnergy (-v) = vectorEnergy v := by simp [vectorEnergy]
  rwa [sub_neg_eq_add, e] at h

theorem vectorEnergy_smul {ι : Type*} [Fintype ι] (c : ℂ) (v : ι → ℂ) :
    vectorEnergy (c • v) = ‖c‖ ^ 2 * vectorEnergy v := by
  simp [vectorEnergy, mul_pow, Finset.mul_sum]

theorem norm_dotProduct_le_energy {ι : Type*} [Fintype ι] (x y : ι → ℂ) :
    ‖x ⬝ᵥ y‖ ≤ (vectorEnergy x + vectorEnergy y) / 2 := by
  have h : ∀ i, ‖x i * y i‖ ≤ (‖x i‖ ^ 2 + ‖y i‖ ^ 2) / 2 := by
    intro i
    rw [norm_mul]
    nlinarith [sq_nonneg (‖x i‖ - ‖y i‖)]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => h i).trans (le_of_eq ?_))
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  rfl

theorem vectorEnergy_vecMul_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Matrix ι ι ℂ) (v : ι → ℂ) {K : ℝ} (hK : 0 ≤ K) (hF : ‖F‖ ≤ K) :
    vectorEnergy (v ᵥ* F) ≤ K ^ 2 * vectorEnergy v := by
  have e : v ᵥ* F = star (Fᴴ *ᵥ star v) := by
    rw [Matrix.star_mulVec, star_star, Matrix.conjTranspose_conjTranspose]
  have hs : ∀ w : ι → ℂ, vectorEnergy (star w) = vectorEnergy w := by
    intro w; simp [vectorEnergy]
  rw [e, hs, ← hs v]
  exact vectorEnergy_mulVec_le Fᴴ (star v) K hK (by rwa [Matrix.l2_opNorm_conjTranspose])

theorem norm_transpose_le {ι : Type*} [Fintype ι] [DecidableEq ι] (F : Matrix ι ι ℂ) :
    ‖Fᵀ‖ ≤ ‖F‖ := by
  refine matrix_norm_le_of_energy _ _ (norm_nonneg _) fun v => ?_
  rw [Matrix.mulVec_transpose]
  exact vectorEnergy_vecMul_le F v (norm_nonneg _) le_rfl

theorem norm_P1_le : ‖(P1 : Matrix (Idx p n) (Idx p n) ℂ)‖ ≤ 1 :=
  blockDiagonal_norm_le _ _ 1 zero_le_one matrix_identity_norm_le_one (by simp)

theorem norm_P2_le : ‖(P2 : Matrix (Idx p n) (Idx p n) ℂ)‖ ≤ 1 :=
  blockDiagonal_norm_le _ _ 1 zero_le_one (by simp)
    (blockDiagonal_norm_le _ _ 1 zero_le_one matrix_identity_norm_le_one (by simp))

/-! ### Schur representation and Ward identities -/

/-- The auxiliary inverse embedded in the lower two blocks, with zero physical block. -/
def D0 (A : Matrix n n ℝ) : Matrix (Idx p n) (Idx p n) ℂ :=
  Matrix.fromBlocks 0 0 0 (auxiliaryBlockInverse (A.map Complex.ofReal))

/-- The Schur factor column `[I; A*Z; -Z]` for real matrix data. -/
def Wmat (A : Matrix n n ℝ) (Z : Matrix n p ℝ) : Matrix (Idx p n) p ℂ :=
  schurFactorCol (A.map Complex.ofReal) (Z.map Complex.ofReal)

/-- `G = (ZᵀAZ + B - z)⁻¹`. -/
noncomputable def Gres (B : Matrix p p ℝ) (A : Matrix n n ℝ) (z : ℂ) (Z : Matrix n p ℝ) :
    Matrix p p ℂ :=
  (physicalShift (B.map Complex.ofReal) (A.map Complex.ofReal) (Z.map Complex.ofReal) z)⁻¹

section Ward
variable {B : Matrix p p ℝ} {A : Matrix n n ℝ} {z : ℂ}

/-- The linearized resolvent is `D0 + W*G*Wᵀ`. -/
theorem J_block (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) :
    Jmat B A z Z = D0 A + Wmat A Z * Gres B A z Z * (Wmat A Z)ᵀ :=
  real_originalPencil_schur B A Z z hB hA hz

theorem norm_D0_le (A : Matrix n n ℝ) :
    ‖(D0 A : Matrix (Idx p n) (Idx p n) ℂ)‖ ≤ 1 + ‖A.map Complex.ofReal‖ :=
  blockDiagonal_norm_le _ _ _ (by positivity) (by simp; positivity)
    (auxiliaryBlockInverse_norm_le _)

theorem norm_W_sq_le (A : Matrix n n ℝ) (Z : Matrix n p ℝ) :
    ‖Wmat A Z‖ ^ 2 ≤ 1 + (1 + ‖A.map Complex.ofReal‖ ^ 2) * ‖Z.map Complex.ofReal‖ ^ 2 :=
  schurFactorCol_norm_sq_le _ _

/-- `Im J = η J P₁ J* = η J* P₁ J`. -/
theorem ward_identity (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) :
    matrixImaginaryPart (Jmat B A z Z) =
        (z.im : ℂ) • (Jmat B A z Z * P1 * (Jmat B A z Z)ᴴ) ∧
      matrixImaginaryPart (Jmat B A z Z) =
        (z.im : ℂ) • ((Jmat B A z Z)ᴴ * P1 * Jmat B A z Z) :=
  real_originalPencil_projected_ward B A Z z hB hA hz

/-- `Im J` is positive semidefinite. -/
theorem imJ_posSemidef (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) :
    (matrixImaginaryPart (Jmat B A z Z)).PosSemidef := by
  have hP : (P1 : Matrix (Idx p n) (Idx p n) ℂ) = P1 * P1ᴴ := by
    simp [P1, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
  have e : Jmat B A z Z * P1 * (Jmat B A z Z)ᴴ =
      (Jmat B A z Z * P1) * (Jmat B A z Z * P1)ᴴ := by
    conv_lhs => rw [hP]
    simp only [Matrix.conjTranspose_mul, mul_assoc]
  rw [(ward_identity hB hA hz Z).1, e]
  exact (Matrix.posSemidef_self_mul_conjTranspose _).smul (by exact_mod_cast hz.le)

/-- `J u` in the coordinates of `I₁` has energy `Im J_{uu} / η`, for real `u`. -/
theorem ward_I1 (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ)
    (u : Idx p n → ℝ) :
    vectorEnergy ((Jmat B A z Z *ᵥ rv u) ∘ Sum.inl) =
      (rv u ⬝ᵥ (Jmat B A z Z *ᵥ rv u)).im / z.im := by
  have h := (projected_ward_scalar_energies (Jmat B A z Z) (rv u) z.im
    (ward_identity hB hA hz Z).2 (ward_identity hB hA hz Z).1).1
  rw [star_rv] at h
  rw [h]; field_simp

theorem J_vecMul (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ)
    (x : Idx p n → ℂ) : x ᵥ* Jmat B A z Z = Jmat B A z Z *ᵥ x := by
  rw [← Matrix.mulVec_transpose, J_symm hB hA hz]

/-- The full energy of the resolvent applied to a real vector is bounded using
the auxiliary inverse, the Schur factor, and its quadratic imaginary part. -/
theorem ward_full_half (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ)
    (u : Idx p n → ℝ) :
    vectorEnergy (Jmat B A z Z *ᵥ rv u) ≤
      2 * ‖(D0 A : Matrix (Idx p n) (Idx p n) ℂ)‖ ^ 2 * vectorEnergy (rv u) +
        2 * ‖Wmat A Z‖ ^ 2 * ((rv u ⬝ᵥ (Jmat B A z Z *ᵥ rv u)).im / z.im) := by
  set g := Gres B A z Z *ᵥ ((Wmat A Z)ᵀ *ᵥ rv u) with hg
  have hJ : Jmat B A z Z *ᵥ rv u = D0 A *ᵥ rv u + Wmat A Z *ᵥ g := by
    rw [J_block hB hA hz, Matrix.add_mulVec, hg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hg1 : (Jmat B A z Z *ᵥ rv u) ∘ Sum.inl = g := by
    rw [hJ]
    ext i
    simp [D0, Wmat, schurFactorCol, colPair, Matrix.mulVec, dotProduct, Matrix.one_apply,
      Fintype.sum_sum_type]
  rw [← ward_I1 hB hA hz Z u, hg1, hJ]
  have h1 := vectorEnergy_add_le (D0 A *ᵥ rv u) (Wmat A Z *ᵥ g)
  have h2 := vectorEnergy_mulVec_le (D0 A) (rv u) _ (norm_nonneg _) le_rfl
  have h3 := vectorEnergy_mulVec_le (Wmat A Z) g _ (norm_nonneg _) le_rfl
  nlinarith

/-- Physical row and column energies equal the quadratic imaginary part divided
by height; the sum of full row and column energies satisfies the stated Schur bound. -/
theorem ward_general (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ)
    (u : Idx p n → ℝ) :
    (∑ a : p, ‖(rv u ᵥ* Jmat B A z Z) (lab1 a)‖ ^ 2 =
        (rv u ⬝ᵥ (Jmat B A z Z *ᵥ rv u)).im / z.im) ∧
      (∑ a : p, ‖(Jmat B A z Z *ᵥ rv u) (lab1 a)‖ ^ 2 =
        (rv u ⬝ᵥ (Jmat B A z Z *ᵥ rv u)).im / z.im) ∧
      ∑ a : Idx p n, (‖(rv u ᵥ* Jmat B A z Z) a‖ ^ 2 + ‖(Jmat B A z Z *ᵥ rv u) a‖ ^ 2) ≤
        4 * ‖(D0 A : Matrix (Idx p n) (Idx p n) ℂ)‖ ^ 2 * vectorEnergy (rv u) +
          4 * ‖Wmat A Z‖ ^ 2 * ((rv u ⬝ᵥ (Jmat B A z Z *ᵥ rv u)).im / z.im) := by
  have h1 := ward_I1 hB hA hz Z u
  have h2 := ward_full_half hB hA hz Z u
  rw [J_vecMul hB hA hz]
  refine ⟨h1, h1, ?_⟩
  rw [Finset.sum_add_distrib]
  change vectorEnergy _ + vectorEnergy _ ≤ _
  linarith

/-- `∂_z J = J P₁ J`. -/
theorem J_hasDerivAt_z (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) :
    HasDerivAt (fun w => Jmat B A w Z) (Jmat B A z Z * P1 * Jmat B A z Z) z :=
  originalPencil_inverse_hasDerivAt_spectral _ _ _ z (real_symmetric_matrix_hermitian B hB)
    (real_symmetric_matrix_hermitian A hA) (real_matrix_adjoint_transpose Z) hz

/-- `‖J‖ ≤ ‖D₀‖ + ‖W‖² / η`. -/
theorem norm_J_le (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) :
    ‖Jmat B A z Z‖ ≤ ‖(D0 A : Matrix (Idx p n) (Idx p n) ℂ)‖ + ‖Wmat A Z‖ ^ 2 / z.im := by
  have hG : ‖Gres B A z Z‖ ≤ z.im⁻¹ :=
    hermitian_shift_inverse_norm _ z (physical_quadratic_isHermitian _ _ _
      (real_symmetric_matrix_hermitian B hB) (real_symmetric_matrix_hermitian A hA)
      (real_matrix_adjoint_transpose Z)) hz
  have hWt : ‖(Wmat A Z)ᵀ‖ = ‖Wmat A Z‖ := by
    have hAt : (A.map Complex.ofReal)ᵀ = A.map Complex.ofReal := by
      rw [← Matrix.transpose_map, hA]
    rw [Wmat, ← schurFactorRow_eq_transpose _ _ hAt, schurFactorRow_eq_adjoint _ _
      (real_symmetric_matrix_hermitian A hA) (real_matrix_adjoint_transpose Z),
      Matrix.l2_opNorm_conjTranspose]
  rw [J_block hB hA hz]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  calc ‖Wmat A Z * Gres B A z Z * (Wmat A Z)ᵀ‖
      ≤ ‖Wmat A Z‖ * ‖Gres B A z Z‖ * ‖(Wmat A Z)ᵀ‖ :=
        (Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ = ‖Wmat A Z‖ ^ 2 * ‖Gres B A z Z‖ := by rw [hWt]; ring
    _ ≤ ‖Wmat A Z‖ ^ 2 * z.im⁻¹ := mul_le_mul_of_nonneg_left hG (sq_nonneg _)
    _ = _ := by rw [div_eq_mul_inv]

end Ward

/-! ### Resolvent words -/

section Words

/-- The four vectors `x`, `y`, and the two coordinate vectors at the selected entry. -/
def Lab (x y : Idx p n → ℂ) (μ : n) (i : p) : Fin 4 → (Idx p n → ℂ) :=
  ![x, y, Pi.single (lab1 i) 1, Pi.single (lab2 μ) 1]

theorem entry_right (M : Matrix (Idx p n) (Idx p n) ℂ) (x : Idx p n → ℂ) (a : Idx p n) :
    (x ᵥ* M) a = x ⬝ᵥ (M *ᵥ Pi.single a 1) := by
  rw [Matrix.dotProduct_mulVec, dotProduct_single, mul_one]

theorem entry_left (M : Matrix (Idx p n) (Idx p n) ℂ) (y : Idx p n → ℂ) (a : Idx p n) :
    (M *ᵥ y) a = Pi.single a 1 ⬝ᵥ (M *ᵥ y) := by
  rw [single_dotProduct, one_mul]

variable {J : Matrix (Idx p n) (Idx p n) ℂ} {x y : Idx p n → ℂ} {μ : n} {i : p} {β : ℝ}

/-- A word `J (D J)^k` between a label and a vector `w`. -/
theorem word_bound (hβ : ∀ a b, ‖Lab x y μ i a ⬝ᵥ (J *ᵥ Lab x y μ i b)‖ ≤ β)
    (w : Idx p n → ℂ) {M : ℝ} (hw : ∀ a, ‖Lab x y μ i a ⬝ᵥ (J *ᵥ w)‖ ≤ M) (k : ℕ) (a : Fin 4) :
    ‖Lab x y μ i a ⬝ᵥ ((J * (Dmat μ i * J) ^ k) *ᵥ w)‖ ≤ (2 * β) ^ k * M := by
  have hβ0 : 0 ≤ β := (norm_nonneg _).trans (hβ 0 0)
  induction k generalizing a with
  | zero => simpa using hw a
  | succ k ih =>
    have e : J * (Dmat μ i * J) ^ (k + 1) = J * Dmat μ i * (J * (Dmat μ i * J) ^ k) := by
      rw [pow_succ']; simp only [mul_assoc]
    rw [e, form_D, entry_right, entry_right, entry_left _ w, entry_left _ w]
    have h1 := hβ a 3
    have h2 := hβ a 2
    have h3 := ih 2
    have h4 := ih 3
    have hM : 0 ≤ (2 * β) ^ k * M := (norm_nonneg _).trans h3
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    calc _ ≤ β * ((2 * β) ^ k * M) + β * ((2 * β) ^ k * M) :=
          add_le_add (mul_le_mul h1 h3 (norm_nonneg _) hβ0) (mul_le_mul h2 h4 (norm_nonneg _) hβ0)
      _ = _ := by rw [pow_succ]; ring

theorem word_transpose (hJ : Jᵀ = J) (k : ℕ) :
    (J * (Dmat μ i * J) ^ k)ᵀ = J * (Dmat μ i * J) ^ k := by
  rw [Matrix.transpose_mul, Matrix.transpose_pow, Matrix.transpose_mul, hJ, D_symm]
  induction k with
  | zero => simp
  | succ k ih =>
    calc (J * Dmat μ i) ^ (k + 1) * J = ((J * Dmat μ i) ^ k * J) * (Dmat μ i * J) := by
          rw [pow_succ]; simp only [mul_assoc]
      _ = J * ((Dmat μ i * J) ^ k * (Dmat μ i * J)) := by rw [ih, mul_assoc]
      _ = _ := by rw [← pow_succ]

omit [DecidableEq p] [DecidableEq n] in
theorem form_transpose (M : Matrix (Idx p n) (Idx p n) ℂ) (u v : Idx p n → ℂ) :
    u ⬝ᵥ (Mᵀ *ᵥ v) = v ⬝ᵥ (M *ᵥ u) := by
  rw [Matrix.mulVec_transpose, dotProduct_comm, Matrix.dotProduct_mulVec]

/-- Two words with a deterministic matrix `G` between them. -/
theorem word_bound_two (hJ : Jᵀ = J)
    (hβ : ∀ a b, ‖Lab x y μ i a ⬝ᵥ (J *ᵥ Lab x y μ i b)‖ ≤ β)
    (G : Matrix (Idx p n) (Idx p n) ℂ) {γ : ℝ}
    (hγ : ∀ a b, ‖Lab x y μ i a ⬝ᵥ ((J * G * J) *ᵥ Lab x y μ i b)‖ ≤ γ) (k l : ℕ) (a b : Fin 4) :
    ‖Lab x y μ i a ⬝ᵥ (((J * (Dmat μ i * J) ^ k) * G * (J * (Dmat μ i * J) ^ l)) *ᵥ
      Lab x y μ i b)‖ ≤ (2 * β) ^ (k + l) * γ := by
  have hW := word_transpose (μ := μ) (i := i) hJ l
  generalize hwl : J * (Dmat μ i * J) ^ l = wl at hW ⊢
  have hright : ∀ c, ‖Lab x y μ i c ⬝ᵥ (J *ᵥ ((G * wl) *ᵥ Lab x y μ i b))‖ ≤ (2 * β) ^ l * γ := by
    intro c
    have e0 : (wl * (Gᵀ * J))ᵀ = J * (G * wl) := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hJ, hW, mul_assoc]
    have e : Lab x y μ i c ⬝ᵥ (J *ᵥ ((G * wl) *ᵥ Lab x y μ i b)) =
        Lab x y μ i b ⬝ᵥ (wl *ᵥ ((Gᵀ * J) *ᵥ Lab x y μ i c)) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← e0, form_transpose]
    rw [e, ← hwl]
    refine word_bound hβ _ (fun a' => ?_) l b
    have e1 : (J * (Gᵀ * J))ᵀ = J * G * J := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hJ]
    have e2 : Lab x y μ i a' ⬝ᵥ (J *ᵥ ((Gᵀ * J) *ᵥ Lab x y μ i c)) =
        Lab x y μ i c ⬝ᵥ ((J * G * J) *ᵥ Lab x y μ i a') := by
      rw [Matrix.mulVec_mulVec, ← e1, form_transpose]
    rw [e2]; exact hγ c a'
  have h := word_bound hβ _ hright k a
  have e3 : (2 * β) ^ (k + l) * γ = (2 * β) ^ k * ((2 * β) ^ l * γ) := by rw [pow_add]; ring
  have e4 : J * (Dmat μ i * J) ^ k * G * wl = J * (Dmat μ i * J) ^ k * (G * wl) := mul_assoc _ _ _
  rw [e3, e4, ← Matrix.mulVec_mulVec]
  exact h

/-! ### Iterated derivatives at the current entry -/

variable {B : Matrix p p ℝ} {A : Matrix n n ℝ} {z : ℂ}

theorem J_iteratedDeriv (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ)
    (μ : n) (i : p) (k : ℕ) :
    iteratedDeriv k (fun t => Jmat B A z (replaceRealEntry Z μ i t)) (Z μ i) =
      ((-1 : ℝ) ^ k * (k.factorial : ℝ)) • (Jmat B A z Z * (Dmat μ i * Jmat B A z Z) ^ k) := by
  have h := congrFun (iteratedDeriv_resolvent_chain (J_hasDerivAt hB hA hz Z μ i) k) (Z μ i)
  simpa only [replaceRealEntry_original] using h

theorem J_contDiff (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ)
    (μ : n) (i : p) (k : ℕ) :
    ContDiff ℝ k (fun t => Jmat B A z (replaceRealEntry Z μ i t)) :=
  resolvent_chain_contDiff (J_hasDerivAt hB hA hz Z μ i) k

theorem form_iteratedDeriv {f : ℝ → Matrix (Idx p n) (Idx p n) ℂ}
    (hf : ∀ k : ℕ, ContDiff ℝ k f) (u v : Idx p n → ℂ) (k : ℕ) (h : ℝ) :
    iteratedDeriv k (fun t => u ⬝ᵥ (f t *ᵥ v)) h = u ⬝ᵥ (iteratedDeriv k f h *ᵥ v) := by
  have hd : ∀ k t, DifferentiableAt ℝ (iteratedDeriv k f) t := fun k t =>
    ((hf (k + 1)).differentiable_iteratedDeriv' k) t
  exact congrFun (iteratedDeriv_continuousLinear_apply (matrixBilinearCLM u v) f hd k) h

omit [DecidableEq p] [DecidableEq n] in
theorem form_real_smul (c : ℝ) (M : Matrix (Idx p n) (Idx p n) ℂ) (u v : Idx p n → ℂ) :
    u ⬝ᵥ ((c • M) *ᵥ v) = c • (u ⬝ᵥ (M *ᵥ v)) := by
  rw [Matrix.smul_mulVec, dotProduct_smul]

theorem norm_sign_factorial (k : ℕ) : ‖((-1 : ℝ) ^ k * (k.factorial : ℝ))‖ = k.factorial := by
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_natCast]

/-- `|∂ʳ J_{ab}| ≤ r! (2β)ʳ β` between two labels. -/
theorem deriv_bound_one (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ)
    (x y : Idx p n → ℂ) (μ : n) (i : p) {β : ℝ}
    (hβ : ∀ a b, ‖Lab x y μ i a ⬝ᵥ (Jmat B A z Z *ᵥ Lab x y μ i b)‖ ≤ β) (r : ℕ) (a b : Fin 4) :
    ‖iteratedDeriv r (fun t => Lab x y μ i a ⬝ᵥ
      (Jmat B A z (replaceRealEntry Z μ i t) *ᵥ Lab x y μ i b)) (Z μ i)‖ ≤
      r.factorial * ((2 * β) ^ r * β) := by
  rw [form_iteratedDeriv (J_contDiff hB hA hz Z μ i), J_iteratedDeriv hB hA hz, form_real_smul,
    norm_smul, norm_sign_factorial]
  exact mul_le_mul_of_nonneg_left (word_bound hβ _ (fun c => hβ c b) r a) (by positivity)

/-- `|∂ʳ (J G J)_{ab}| ≤ (r+1) r! (2β)ʳ γ` between two labels. -/
theorem deriv_bound_two (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ)
    (x y : Idx p n → ℂ) (μ : n) (i : p) {β γ : ℝ}
    (hβ : ∀ a b, ‖Lab x y μ i a ⬝ᵥ (Jmat B A z Z *ᵥ Lab x y μ i b)‖ ≤ β)
    (G : Matrix (Idx p n) (Idx p n) ℂ)
    (hγ : ∀ a b, ‖Lab x y μ i a ⬝ᵥ ((Jmat B A z Z * G * Jmat B A z Z) *ᵥ Lab x y μ i b)‖ ≤ γ)
    (r : ℕ) (a b : Fin 4) :
    ‖iteratedDeriv r (fun t => Lab x y μ i a ⬝ᵥ
      ((Jmat B A z (replaceRealEntry Z μ i t) * G * Jmat B A z (replaceRealEntry Z μ i t)) *ᵥ
        Lab x y μ i b)) (Z μ i)‖ ≤ (r + 1) * r.factorial * ((2 * β) ^ r * γ) := by
  have hg := J_contDiff hB hA hz Z μ i
  have hgG : ∀ k : ℕ, ContDiff ℝ k (fun t => Jmat B A z (replaceRealEntry Z μ i t) * G) :=
    fun k => (hg k).mul contDiff_const
  have hG : ∀ k : ℕ, iteratedDeriv k (fun t => Jmat B A z (replaceRealEntry Z μ i t) * G)
      (Z μ i) = ((-1 : ℝ) ^ k * (k.factorial : ℝ)) •
        (Jmat B A z Z * (Dmat μ i * Jmat B A z Z) ^ k * G) := by
    intro k
    have hd : ∀ k t, DifferentiableAt ℝ (iteratedDeriv k
        (fun t => Jmat B A z (replaceRealEntry Z μ i t))) t := fun k t =>
      ((hg (k + 1)).differentiable_iteratedDeriv' k) t
    have h := congrFun (iteratedDeriv_continuousLinear_apply
      ((ContinuousLinearMap.mul ℝ (Matrix (Idx p n) (Idx p n) ℂ)).flip G) _ hd k) (Z μ i)
    refine h.trans ?_
    change iteratedDeriv k _ (Z μ i) * G = _
    rw [J_iteratedDeriv hB hA hz, Matrix.smul_mul]
  rw [form_iteratedDeriv (fun k => (hgG k).mul (hg k)),
    iteratedDeriv_fun_mul (hgG r).contDiffAt (hg r).contDiffAt, Matrix.sum_mulVec, dotProduct_sum]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ k ∈ Finset.range (r + 1), ‖Lab x y μ i a ⬝ᵥ
      (((r.choose k : Matrix (Idx p n) (Idx p n) ℂ) *
        iteratedDeriv k (fun t => Jmat B A z (replaceRealEntry Z μ i t) * G) (Z μ i) *
        iteratedDeriv (r - k) (fun t => Jmat B A z (replaceRealEntry Z μ i t)) (Z μ i)) *ᵥ
          Lab x y μ i b)‖ ≤ r.factorial * ((2 * β) ^ r * γ) := by
    intro k hk
    have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have e : ((r.choose k : Matrix (Idx p n) (Idx p n) ℂ) *
        iteratedDeriv k (fun t => Jmat B A z (replaceRealEntry Z μ i t) * G) (Z μ i) *
        iteratedDeriv (r - k) (fun t => Jmat B A z (replaceRealEntry Z μ i t)) (Z μ i)) =
        ((r.choose k : ℝ) * (((-1 : ℝ) ^ k * (k.factorial : ℝ)) *
          ((-1 : ℝ) ^ (r - k) * ((r - k).factorial : ℝ)))) •
        (Jmat B A z Z * (Dmat μ i * Jmat B A z Z) ^ k * G *
          (Jmat B A z Z * (Dmat μ i * Jmat B A z Z) ^ (r - k))) := by
      have hc : (r.choose k : Matrix (Idx p n) (Idx p n) ℂ) = (r.choose k : ℝ) • 1 := by
        rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_one]
      rw [hG, J_iteratedDeriv hB hA hz, hc]
      simp only [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul]
      congr 1
      ring
    rw [e, form_real_smul, norm_smul, norm_mul, norm_mul, norm_sign_factorial, norm_sign_factorial,
      Real.norm_natCast]
    have hf : (r.choose k : ℝ) * ((k.factorial : ℝ) * ((r - k).factorial : ℝ)) = r.factorial := by
      rw [← mul_assoc]; exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkr
    rw [hf]
    have h := word_bound_two (J_symm hB hA hz Z) hβ G hγ k (r - k) a b
    rw [Nat.add_sub_cancel' hkr] at h
    exact mul_le_mul_of_nonneg_left h (by positivity)
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast; ring

end Words

end AnisotropicLocalLaws
