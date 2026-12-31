import AnisotropicLocalLaws.LinearAlgebra.Diagonalization
import AnisotropicLocalLaws.Resolvent.PerturbedDyson

/-! # Spectral bounds, projections, and rank factorizations

`lamMin_iff` equates a spectral lower bound with a quadratic form bound.
`KerProj` describes orthogonal projection onto an eigenspace.
`exists_rankFactor` factors a real symmetric matrix through an invertible matrix of its rank.
-/


open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section Dot
variable {k l : Type*} [Fintype k] [Fintype l]

theorem mulVec_dot (M : Matrix k l ℝ) (x : l → ℝ) (y : k → ℝ) :
    (M *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Mᵀ *ᵥ y) := by
  rw [Matrix.mulVec_transpose, dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm]

theorem dot_self_nonneg (x : k → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

theorem eq_zero_of_dot_self_le {x : k → ℝ} (h : x ⬝ᵥ x ≤ 0) : x = 0 :=
  dotProduct_self_eq_zero.mp (le_antisymm h (dot_self_nonneg x))

/-- An isometry `UᵀU = 1` preserves the dot product. -/
theorem isom_dot [DecidableEq l] {U : Matrix k l ℝ} (hU : Uᵀ * U = 1) (x y : l → ℝ) :
    (U *ᵥ x) ⬝ᵥ (U *ᵥ y) = x ⬝ᵥ y := by
  rw [mulVec_dot, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]

/-- Young's inequality for the dot product. -/
theorem two_abs_dot_le (x y : k → ℝ) {t : ℝ} (ht : 0 < t) :
    2 * |x ⬝ᵥ y| ≤ t * (x ⬝ᵥ x) + t⁻¹ * (y ⬝ᵥ y) := by
  have h : ∀ i, 2 * |x i * y i| ≤ t * (x i * x i) + t⁻¹ * (y i * y i) := by
    intro i
    have h1 : t * (x i * x i) + t⁻¹ * (y i * y i) - 2 * |x i * y i| =
        t⁻¹ * (t * |x i| - |y i|) ^ 2 := by
      rw [abs_mul, ← abs_mul_abs_self (x i), ← abs_mul_abs_self (y i)]
      field_simp
      ring
    have h2 : 0 ≤ t⁻¹ * (t * |x i| - |y i|) ^ 2 := by positivity
    linarith
  calc 2 * |x ⬝ᵥ y| ≤ 2 * ∑ i, |x i * y i| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
    _ ≤ ∑ i, (t * (x i * x i) + t⁻¹ * (y i * y i)) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum, dotProduct]

theorem norm_sq_toLp_ofReal (x : k → ℝ) :
    ‖(WithLp.toLp 2 (fun i => (x i : ℂ)) : EuclideanSpace ℂ k)‖ ^ 2 = x ⬝ᵥ x := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ => by
    rw [show (WithLp.toLp 2 (fun i => (x i : ℂ)) : EuclideanSpace ℂ k) i = (x i : ℂ) from rfl,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, sq]

/-- `|Zᵀu|² ≤ C²|u|²` when `‖Z‖ ≤ C`. -/
theorem mulVec_transpose_sq_le [DecidableEq k] [DecidableEq l] {Z : Matrix k l ℝ} {C : ℝ}
    (hZ : ‖cx Z‖ ≤ C) (u : k → ℝ) :
    (Zᵀ *ᵥ u) ⬝ᵥ (Zᵀ *ᵥ u) ≤ C ^ 2 * (u ⬝ᵥ u) := by
  have hZt : ‖(cx Z)ᴴ‖ = ‖cx Z‖ := Matrix.l2_opNorm_conjTranspose _
  have h := Matrix.l2_opNorm_mulVec (cx Z)ᴴ (WithLp.toLp 2 (fun i => (u i : ℂ)))
  have e : (cx Z)ᴴ *ᵥ (fun i => (u i : ℂ)) = fun i => (((Zᵀ *ᵥ u) i : ℝ) : ℂ) := by
    ext i
    simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
  have h' : ‖(WithLp.toLp 2 (fun i => (((Zᵀ *ᵥ u) i : ℝ) : ℂ)) : EuclideanSpace ℂ l)‖ ≤
      C * ‖(WithLp.toLp 2 (fun i => (u i : ℂ)) : EuclideanSpace ℂ k)‖ := by
    rw [← e]
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [hZt]; exact hZ
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h' 2
  rwa [mul_pow, norm_sq_toLp_ofReal, norm_sq_toLp_ofReal] at h2

end Dot

section Spec
variable {k : Type*} [Fintype k] [DecidableEq k]

/-- `μ ∈ spec M` exactly when `M v = μ v` for some `v ≠ 0`. -/
theorem mem_spectrum_iff_mulVec (M : Matrix k k ℝ) (μ : ℝ) :
    μ ∈ spectrum ℝ M ↔ ∃ v : k → ℝ, v ≠ 0 ∧ M *ᵥ v = μ • v := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v => and_congr_right fun _ => ?_
  rw [Matrix.sub_mulVec, sub_eq_zero, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
    Matrix.one_mulVec]
  exact eq_comm

/-- Orthogonal diagonalization, with the entries identified as eigenvalues. -/
theorem exists_diag_spec {M : Matrix k k ℝ} (hM : Mᵀ = M) :
    ∃ (O : Matrix k k ℝ) (d : k → ℝ), Oᵀ * O = 1 ∧ O * Oᵀ = 1 ∧
      M = O * Matrix.diagonal d * Oᵀ ∧ (∀ i, d i ∈ spectrum ℝ M) ∧
      ∀ i, M *ᵥ (O *ᵥ Pi.single i 1) = d i • (O *ᵥ Pi.single i 1) := by
  obtain ⟨O, d, hO, hd⟩ := AnisotropicLocalLaws.Diagonalization.exists_diagonalization M hM
  have hO' : O * Oᵀ = 1 := mul_eq_one_comm.mp hO
  have he : ∀ i, M *ᵥ (O *ᵥ Pi.single i 1) = d i • (O *ᵥ Pi.single i 1) := by
    intro i
    rw [hd, Matrix.mulVec_mulVec, Matrix.mul_assoc _ Oᵀ O, hO, Matrix.mul_one,
      ← Matrix.mulVec_mulVec, Matrix.diagonal_mulVec_single, mul_one, ← Matrix.mulVec_smul]
    congr 1
    ext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  refine ⟨O, d, hO, hO', hd, fun i => (mem_spectrum_iff_mulVec M _).mpr ⟨_, ?_, he i⟩, he⟩
  intro h0
  have h1 := isom_dot hO (Pi.single i 1) (Pi.single i 1)
  rw [h0] at h1
  simp at h1

/-- **`λ_min(M) ≥ λ₀`**, spectral form and quadratic form, for a symmetric matrix `M`. -/
theorem lamMin_iff {M : Matrix k k ℝ} (hM : Mᵀ = M) (c : ℝ) :
    (∀ μ ∈ spectrum ℝ M, c ≤ μ) ↔ ∀ w : k → ℝ, c * (w ⬝ᵥ w) ≤ w ⬝ᵥ (M *ᵥ w) := by
  constructor
  · intro h w
    obtain ⟨O, d, hO, hO', hd, hs, -⟩ := exists_diag_spec hM
    have hOt : Oᵀᵀ * Oᵀ = 1 := by rw [Matrix.transpose_transpose]; exact hO'
    have e1 : w ⬝ᵥ (M *ᵥ w) = (Oᵀ *ᵥ w) ⬝ᵥ (Matrix.diagonal d *ᵥ (Oᵀ *ᵥ w)) := by
      rw [mulVec_dot Oᵀ, Matrix.transpose_transpose, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        ← hd]
    rw [e1, ← isom_dot hOt w w, dotProduct, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Matrix.mulVec_diagonal]
    nlinarith [h _ (hs i), mul_self_nonneg ((Oᵀ *ᵥ w) i)]
  · intro h μ hμ
    obtain ⟨v, hv, hMv⟩ := (mem_spectrum_iff_mulVec M μ).mp hμ
    have h1 := h v
    rw [hMv, dotProduct_smul, smul_eq_mul] at h1
    have h2 : 0 < v ⬝ᵥ v := lt_of_not_ge fun h0 => hv (eq_zero_of_dot_self_le h0)
    exact le_of_mul_le_mul_right h1 h2

/-- If every nonzero eigenvalue `a` of `A` has `|a| ≥ c`, then `|⟨Ax, x⟩| ≤ c⁻¹ |Ax|²`. This is
`‖A_r⁻¹‖ ≤ 1/c` without the factorization `A = U A_r Uᵀ`. -/
theorem abs_dot_le_of_spec {A : Matrix k k ℝ} (hA : Aᵀ = A) {c : ℝ} (hc : 0 < c)
    (h : ∀ a ∈ spectrum ℝ A, a ≠ 0 → c ≤ |a|) (x : k → ℝ) :
    |(A *ᵥ x) ⬝ᵥ x| ≤ c⁻¹ * ((A *ᵥ x) ⬝ᵥ (A *ᵥ x)) := by
  obtain ⟨O, d, hO, hO', hd, hs, -⟩ := exists_diag_spec hA
  have hOt : Oᵀᵀ * Oᵀ = 1 := by rw [Matrix.transpose_transpose]; exact hO'
  have e : Oᵀ *ᵥ (A *ᵥ x) = Matrix.diagonal d *ᵥ (Oᵀ *ᵥ x) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hd, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hO, Matrix.one_mul]
  rw [← isom_dot hOt (A *ᵥ x) x, ← isom_dot hOt (A *ᵥ x) (A *ᵥ x), e, dotProduct, dotProduct,
    Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Matrix.mulVec_diagonal]
  set t := (Oᵀ *ᵥ x) i
  by_cases h0 : d i = 0
  · simp [h0]
  have h1 : 1 ≤ c⁻¹ * |d i| := by
    rw [← inv_mul_cancel₀ hc.ne']
    exact mul_le_mul_of_nonneg_left (h _ (hs i) h0) (inv_nonneg.mpr hc.le)
  have h2 : |d i * t * t| = |d i| * (t * t) := by
    rw [mul_assoc, abs_mul, abs_of_nonneg (mul_self_nonneg t)]
  have h3 : c⁻¹ * (d i * t * (d i * t)) = c⁻¹ * |d i| * (|d i| * (t * t)) := by
    rw [show d i * t * (d i * t) = d i * d i * (t * t) by ring, ← abs_mul_abs_self (d i)]; ring
  rw [h2, h3]
  exact le_mul_of_one_le_left (mul_nonneg (abs_nonneg _) (mul_self_nonneg t)) h1

/-- `P` is the orthogonal projection onto the eigenspace of `B` at `γ`. -/
structure KerProj (B : Matrix k k ℝ) (γ : ℝ) (P : Matrix k k ℝ) : Prop where
  symm : Pᵀ = P
  idem : P * P = P
  fix_iff : ∀ v : k → ℝ, P *ᵥ v = v ↔ B *ᵥ v = γ • v

section KerProj
variable {B P Q : Matrix k k ℝ} {γ : ℝ}

omit [DecidableEq k] in
theorem KerProj.apply_mem (h : KerProj B γ P) (v : k → ℝ) : B *ᵥ (P *ᵥ v) = γ • (P *ᵥ v) :=
  (h.fix_iff _).mp (by rw [Matrix.mulVec_mulVec, h.idem])

/-- `P B v = γ P v`, for symmetric `B`. -/
theorem KerProj.apply_B (h : KerProj B γ P) (hB : Bᵀ = B) (v : k → ℝ) :
    P *ᵥ (B *ᵥ v) = γ • (P *ᵥ v) := by
  have e : B * P = γ • P := Matrix.ext_of_mulVec_single fun i => by
    rw [← Matrix.mulVec_mulVec, h.apply_mem, Matrix.smul_mulVec]
  have e' : P * B = γ • P := by
    have := congrArg Matrix.transpose e
    rwa [Matrix.transpose_mul, Matrix.transpose_smul, h.symm, hB] at this
  rw [Matrix.mulVec_mulVec, e', Matrix.smul_mulVec]

omit [DecidableEq k] in
theorem KerProj.dot (h : KerProj B γ P) (x y : k → ℝ) : (P *ᵥ x) ⬝ᵥ y = (P *ᵥ x) ⬝ᵥ (P *ᵥ y) := by
  rw [mulVec_dot P x (P *ᵥ y), h.symm, Matrix.mulVec_mulVec, h.idem, mulVec_dot, h.symm]

/-- The orthogonal projection onto `ker(B - γ I)` exists. -/
theorem KerProj.exists_of_symm (hB : Bᵀ = B) (γ : ℝ) : ∃ P, KerProj B γ P := by
  obtain ⟨O, d, hO, hO', hd, -, -⟩ := exists_diag_spec hB
  set f : k → ℝ := fun i => if d i = γ then 1 else 0 with hf
  refine ⟨O * Matrix.diagonal f * Oᵀ, ?_, ?_, fun v => ?_⟩
  · simp [Matrix.transpose_mul, Matrix.mul_assoc]
  · calc O * Matrix.diagonal f * Oᵀ * (O * Matrix.diagonal f * Oᵀ)
        = O * (Matrix.diagonal f * (Oᵀ * O) * Matrix.diagonal f) * Oᵀ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [hO, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          congr 3
          ext i
          simp [hf]
  · have key : ∀ (g : k → ℝ) (c : ℝ), (O * Matrix.diagonal g * Oᵀ) *ᵥ v = c • v ↔
        ∀ i, g i * (Oᵀ *ᵥ v) i = c * (Oᵀ *ᵥ v) i := by
      intro g c
      have hv : v = O *ᵥ (Oᵀ *ᵥ v) := by rw [Matrix.mulVec_mulVec, hO', Matrix.one_mulVec]
      constructor
      · intro h i
        have h1 := congrArg (fun x => (Oᵀ *ᵥ x) i) h
        simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hO, Matrix.one_mul,
          Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at h1
        rwa [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal] at h1
      · intro h
        have h1 : Matrix.diagonal g *ᵥ (Oᵀ *ᵥ v) = c • (Oᵀ *ᵥ v) := by
          ext i; rw [Matrix.mulVec_diagonal]; exact h i
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_smul, ← hv]
    have h1 := key f 1
    rw [one_smul] at h1
    rw [h1, hd, key d γ]
    refine forall_congr' fun i => ?_
    by_cases hi : d i = γ
    · simp [hf, hi]
    · simp only [hf, hi, ite_false, zero_mul, one_mul]
      constructor
      · intro h; rw [← h]; simp
      · intro h
        by_contra h0
        exact hi (mul_right_cancel₀ (fun h2 => h0 h2.symm) h)

/-- A spectral gap away from `γ` bounds `B - E` below on the kernel of `P`. -/
theorem KerProj.sq_gap_le (h : KerProj B γ P) (hB : Bᵀ = B) {E δ : ℝ} (hδ : 0 ≤ δ)
    (hs : ∀ b ∈ spectrum ℝ B, b ≠ γ → δ ≤ |b - E|) {x : k → ℝ} (hx : P *ᵥ x = 0) :
    δ ^ 2 * (x ⬝ᵥ x) ≤ (B *ᵥ x - E • x) ⬝ᵥ (B *ᵥ x - E • x) := by
  obtain ⟨O, d, hO, hO', hd, hsp, he⟩ := exists_diag_spec hB
  have hOt : Oᵀᵀ * Oᵀ = 1 := by rw [Matrix.transpose_transpose]; exact hO'
  have e : Oᵀ *ᵥ (B *ᵥ x) = Matrix.diagonal d *ᵥ (Oᵀ *ᵥ x) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hd, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hO, Matrix.one_mul]
  rw [← isom_dot hOt x x, ← isom_dot hOt (B *ᵥ x - E • x) (B *ᵥ x - E • x), Matrix.mulVec_sub,
    e, Matrix.mulVec_smul, dotProduct, dotProduct, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Pi.sub_apply, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  by_cases hi : d i = γ
  · have h0 : (Oᵀ *ᵥ x) i = 0 := by
      have h1 : P *ᵥ (O *ᵥ Pi.single i 1) = O *ᵥ Pi.single i 1 :=
        (h.fix_iff _).mpr (by rw [he i, hi])
      have h2 : (O *ᵥ Pi.single i 1) ⬝ᵥ x = (Oᵀ *ᵥ x) i := by
        rw [mulVec_dot, single_dotProduct, one_mul]
      rw [← h2, ← h1, h.dot, hx, dotProduct_zero]
    simp [h0]
  · have h1 := pow_le_pow_left₀ hδ (hs _ (hsp i) hi) 2
    rw [sq_abs] at h1
    nlinarith [mul_self_nonneg ((Oᵀ *ᵥ x) i)]

end KerProj

/-- An isometric factorization `A = U Ar Uᵀ` with symmetric invertible `Ar`. -/
structure RankFactor {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix k k ℝ)
    (U : Matrix k ι ℝ) (Ar : Matrix ι ι ℝ) : Prop where
  isom : Uᵀ * U = 1
  symm : Arᵀ = Ar
  unit : IsUnit Ar
  eq : A = U * Ar * Uᵀ

section RankFactor
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix k k ℝ} {U : Matrix k ι ℝ}
  {Ar : Matrix ι ι ℝ}

omit [DecidableEq k] in
theorem RankFactor.mulVec_eq (h : RankFactor A U Ar) (x : k → ℝ) :
    A *ᵥ x = U *ᵥ (Ar *ᵥ (Uᵀ *ᵥ x)) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← h.eq]

omit [DecidableEq k] in
/-- The size of `A_r` is the rank of `A`. -/
theorem RankFactor.rank_eq (h : RankFactor A U Ar) : A.rank = Fintype.card ι := by
  apply le_antisymm
  · rw [h.eq]
    exact ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_left _ _)).trans
      (Matrix.rank_le_card_width U)
  · have e : Uᵀ * A * U = Ar := by
      rw [h.eq]
      calc Uᵀ * (U * Ar * Uᵀ) * U = (Uᵀ * U) * Ar * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
        _ = Ar := by rw [h.isom, Matrix.one_mul, Matrix.mul_one]
    calc Fintype.card ι = Ar.rank := (Matrix.rank_of_isUnit Ar h.unit).symm
      _ ≤ A.rank := by
        rw [← e]
        exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

end RankFactor

theorem rankFactor_of_diag {ι : Type*} [Fintype ι] [DecidableEq ι] {A O : Matrix k k ℝ}
    {d : k → ℝ} (hO : Oᵀ * O = 1) (hd : A = O * Matrix.diagonal d * Oᵀ)
    (σ : ι ≃ {i // d i ≠ 0}) :
    RankFactor A (O.submatrix id fun x => (σ x : k)) (Matrix.diagonal fun x => d (σ x)) := by
  refine ⟨?_, Matrix.diagonal_transpose _, ?_, ?_⟩
  · ext i j
    have h := congrFun (congrFun hO (σ i)) (σ j)
    have e : ((σ i : k) = σ j) ↔ i = j := by rw [← Subtype.ext_iff, σ.injective.eq_iff]
    simpa [Matrix.mul_apply, Matrix.one_apply, e] using h
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => (σ i).2
  · conv_lhs => rw [hd]
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
    rw [σ.sum_comp fun x : {i // d i ≠ 0} => O i x * d x * O j x,
      ← Finset.sum_subtype (Finset.univ.filter fun x => d x ≠ 0) (by simp)
        fun x => O i x * d x * O j x]
    refine (Finset.sum_filter_of_ne (p := fun x => d x ≠ 0) fun x _ hx h0 => hx ?_).symm
    rw [h0, mul_zero, zero_mul]

/-- A real symmetric matrix has an isometric factorization of size equal to its rank. -/
theorem exists_rankFactor {A : Matrix k k ℝ} (hA : Aᵀ = A) :
    ∃ (U : Matrix k (Fin A.rank) ℝ) (Ar : Matrix (Fin A.rank) (Fin A.rank) ℝ),
      RankFactor A U Ar := by
  classical
  obtain ⟨O, d, hO, -, hd, -, -⟩ := exists_diag_spec hA
  have hr := (rankFactor_of_diag hO hd (Equiv.refl _)).rank_eq
  exact ⟨_, _, rankFactor_of_diag hO hd
    ((finCongr hr).trans (Fintype.equivFin {i // d i ≠ 0}).symm)⟩

end Spec

end AnisotropicLocalLaws
