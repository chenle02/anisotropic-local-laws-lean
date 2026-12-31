import AnisotropicLocalLaws.BoundedSupport.Subdomains

/-! # Resolvent estimates for removing truncation

`Jmat_sub` gives the resolvent identity for two real noise matrices.
`untrunc_bilinear` bounds their bilinear resolvent difference through vector norms.
`untrunc_aniso` and the averaged estimate give stochastic scale 1/(n²η)
under high probability norm closeness and boundedness assumptions.
Further transfer results remove arbitrary small powers of n from local-law scales.
-/

open MeasureTheory Filter Finset
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section Det
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ} {z : ℂ}

/-- The Euclidean norm of a complex vector. -/
noncomputable def en {ι : Type*} [Fintype ι] (v : ι → ℂ) : ℝ :=
  ‖(EuclideanSpace.equiv ι ℂ).symm v‖

theorem en_nonneg {ι : Type*} [Fintype ι] (v : ι → ℂ) : 0 ≤ en v := norm_nonneg _

theorem en_sq {ι : Type*} [Fintype ι] (v : ι → ℂ) : en v ^ 2 = vectorEnergy v :=
  (vectorEnergy_eq_norm_sq v).symm

theorem en_sub_le {ι : Type*} [Fintype ι] (a b : ι → ℂ) : en (a - b) ≤ en a + en b := by
  unfold en
  rw [map_sub]
  exact norm_sub_le _ _

theorem en_mulVec_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (M : Matrix ι κ ℂ)
    (v : κ → ℂ) : en (M *ᵥ v) ≤ ‖M‖ * en v :=
  Matrix.l2_opNorm_mulVec M ((EuclideanSpace.equiv κ ℂ).symm v)

/-- Cauchy-Schwarz for the bilinear form `x ⬝ᵥ y`. -/
theorem norm_dotProduct_le_en {ι : Type*} [Fintype ι] (x y : ι → ℂ) :
    ‖x ⬝ᵥ y‖ ≤ en x * en y := by
  have h1 : ‖x ⬝ᵥ y‖ ≤ ∑ i, ‖x i‖ * ‖y i‖ := by
    unfold dotProduct
    exact (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => norm_mul _ _))
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) (fun i => ‖x i‖)
    (fun i => ‖y i‖)
  have e : en x * en y = √(vectorEnergy x * vectorEnergy y) := by
    rw [← en_sq, ← en_sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (en_nonneg _),
      Real.sqrt_sq (en_nonneg _)]
  rw [e]
  exact h1.trans ((le_abs_self _).trans (Real.abs_le_sqrt h2))

/-- For real symmetric `A` and `B`, real `Z` and `Im z > 0`, the pencil is invertible. -/
theorem pencil_isUnit (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) :
    IsUnit (originalPencil (B.map Complex.ofReal) (A.map Complex.ofReal) (Z.map Complex.ofReal)
      z) :=
  originalPencil_isUnit _ _ _ z (real_symmetric_matrix_hermitian B hB)
    (real_symmetric_matrix_hermitian A hA) (real_matrix_adjoint_transpose Z) hz

/-- **The resolvent identity in `Z`**: `J - J' = -J (X - X') J'`. -/
theorem Jmat_sub (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z Z' : Matrix n p ℝ) :
    Jmat B A z Z - Jmat B A z Z' = -(Jmat B A z Z * (Xmat Z - Xmat Z') * Jmat B A z Z') := by
  set L := originalPencil (B.map Complex.ofReal) (A.map Complex.ofReal) (Z.map Complex.ofReal) z
  set L' := originalPencil (B.map Complex.ofReal) (A.map Complex.ofReal) (Z'.map Complex.ofReal) z
  have h1 : Jmat B A z Z * L = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (pencil_isUnit hB hA hz Z))
  have h2 : L' * Jmat B A z Z' = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (pencil_isUnit hB hA hz Z'))
  have hLL : L - L' = Xmat Z - Xmat Z' := by
    simp only [L, L', originalPencil_eq_deterministic_add_noise, Xmat]; abel
  calc Jmat B A z Z - Jmat B A z Z'
      = Jmat B A z Z * L' * Jmat B A z Z' - Jmat B A z Z * L * Jmat B A z Z' := by
        rw [mul_assoc, h2, mul_one, h1, one_mul]
    _ = -(Jmat B A z Z * (L - L') * Jmat B A z Z') := by
        rw [mul_sub, sub_mul]; abel
    _ = _ := by rw [hLL]

/-- `‖X - X'‖ ≤ ‖Z - Z'‖`. -/
theorem norm_Xmat_sub_le (Z Z' : Matrix n p ℝ) :
    ‖(Xmat Z - Xmat Z' : Matrix (Idx p n) (Idx p n) ℂ)‖ ≤ ‖(Z - Z').map Complex.ofReal‖ := by
  have e : (Xmat Z - Xmat Z' : Matrix (Idx p n) (Idx p n) ℂ) = Xmat (Z - Z') := by
    ext (a | a | a) (b | b | b) <;>
      simp [Xmat, realNoiseMatrix, Matrix.fromBlocks, rowPair, colPair, Matrix.sub_apply]
  rw [e]
  exact RealNoiseNorm.real_realNoiseMatrix_opNorm_le (Z - Z')

/-- `|J u| ≤ (1 + ‖J‖ δ) |J' u|` when `‖Z - Z'‖ ≤ δ`. -/
theorem en_J_le (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z Z' : Matrix n p ℝ) {δ : ℝ}
    (hδ : ‖(Z - Z').map Complex.ofReal‖ ≤ δ) (x : Idx p n → ℂ) :
    en (Jmat B A z Z *ᵥ x) ≤ (1 + ‖Jmat B A z Z‖ * δ) * en (Jmat B A z Z' *ᵥ x) := by
  have hJ := Jmat_sub hB hA hz Z Z'
  have hJ' : Jmat B A z Z = Jmat B A z Z' - Jmat B A z Z * (Xmat Z - Xmat Z') * Jmat B A z Z' :=
    calc Jmat B A z Z = (Jmat B A z Z - Jmat B A z Z') + Jmat B A z Z' := by abel
      _ = -(Jmat B A z Z * (Xmat Z - Xmat Z') * Jmat B A z Z') + Jmat B A z Z' := by rw [hJ]
      _ = _ := by abel
  have e : Jmat B A z Z *ᵥ x = Jmat B A z Z' *ᵥ x -
      (Jmat B A z Z * (Xmat Z - Xmat Z')) *ᵥ (Jmat B A z Z' *ᵥ x) := by
    conv_lhs => rw [hJ']
    rw [Matrix.sub_mulVec, Matrix.mulVec_mulVec]
  rw [e]
  refine (en_sub_le _ _).trans ?_
  have h1 := en_mulVec_le (Jmat B A z Z * (Xmat Z - Xmat Z')) (Jmat B A z Z' *ᵥ x)
  have h2 : ‖Jmat B A z Z * (Xmat Z - Xmat Z')‖ ≤ ‖Jmat B A z Z‖ * δ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ((norm_Xmat_sub_le Z Z').trans hδ)
      (norm_nonneg _))
  have h3 := en_nonneg (Jmat B A z Z' *ᵥ x)
  nlinarith

/-- For real u and v and matrix difference at most δ, the bilinear resolvent
difference is at most `(1 + ‖J‖δ) δ ‖J′u‖ ‖J′v‖`. -/
theorem untrunc_bilinear (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z Z' : Matrix n p ℝ)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : ‖(Z - Z').map Complex.ofReal‖ ≤ δ) (u v : Idx p n → ℝ) :
    ‖rv u ⬝ᵥ ((Jmat B A z Z - Jmat B A z Z') *ᵥ rv v)‖ ≤
      (1 + ‖Jmat B A z Z‖ * δ) * δ * (en (Jmat B A z Z' *ᵥ rv u) * en (Jmat B A z Z' *ᵥ rv v)) := by
  rw [Jmat_sub hB hA hz Z Z', Matrix.neg_mulVec, dotProduct_neg, norm_neg,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    J_vecMul hB hA hz Z]
  refine (norm_dotProduct_le_en _ _).trans ?_
  have h1 := en_J_le hB hA hz Z Z' hδ (rv u)
  have h2 := en_mulVec_le (Xmat Z - Xmat Z') (Jmat B A z Z' *ᵥ rv v)
  have h3 := (norm_Xmat_sub_le Z Z').trans hδ
  have a0 := en_nonneg (Jmat B A z Z' *ᵥ rv u)
  have b0 := en_nonneg (Jmat B A z Z' *ᵥ rv v)
  have c0 := en_nonneg (Jmat B A z Z *ᵥ rv u)
  have hJ0 := norm_nonneg (Jmat B A z Z)
  calc en (Jmat B A z Z *ᵥ rv u) * en ((Xmat Z - Xmat Z') *ᵥ (Jmat B A z Z' *ᵥ rv v))
      ≤ ((1 + ‖Jmat B A z Z‖ * δ) * en (Jmat B A z Z' *ᵥ rv u)) *
          (δ * en (Jmat B A z Z' *ᵥ rv v)) := by
        apply mul_le_mul h1 (h2.trans (mul_le_mul_of_nonneg_right h3 b0))
          (en_nonneg _) (by positivity)
    _ = _ := by ring

/-- If the noise matrices differ in norm by at most δ, their empirical transforms
differ by at most `n⁻¹ (1 + ‖J‖δ) δ` times the sum of squared J′ column norms
in the first block. -/
theorem untrunc_avg (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z Z' : Matrix n p ℝ)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : ‖(Z - Z').map Complex.ofReal‖ ≤ δ) :
    ‖mn B A z Z - mn B A z Z'‖ ≤ (Fintype.card n : ℝ)⁻¹ * ((1 + ‖Jmat B A z Z‖ * δ) * δ *
      ∑ i : p, en (Jmat B A z Z' *ᵥ rv (Pi.single (lab1 i : Idx p n) (1 : ℝ))) ^ 2) := by
  have e : mn B A z Z - mn B A z Z' = ninv n * ∑ i : p,
      rv (Pi.single (lab1 i : Idx p n) (1 : ℝ)) ⬝ᵥ
        ((Jmat B A z Z - Jmat B A z Z') *ᵥ rv (Pi.single (lab1 i : Idx p n) (1 : ℝ))) := by
    rw [mn, mn, ← mul_sub, ← Matrix.trace_sub]
    congr 1
    simp only [Matrix.trace, Matrix.diag_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [entry_single]
    rfl
  rw [e, norm_mul, ninv, norm_inv, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := untrunc_bilinear hB hA hz Z Z' hδ0 hδ (Pi.single (lab1 i : Idx p n) (1 : ℝ))
    (Pi.single (lab1 i : Idx p n) (1 : ℝ))
  rw [← sq] at h
  exact h

end Det

section Prob
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]

/-- Domination of squares implies domination when the comparison scale is nonnegative. -/
theorem SDom.of_sq {U : ℕ → Type*} {ξ ζ : ∀ n, U n → Ω n → ℝ}
    (hζ : ∀ n u ω, 0 ≤ ζ n u ω)
    (h : SDom μ (fun n u ω => ξ n u ω ^ 2) (fun n u ω => ζ n u ω ^ 2)) : SDom μ ξ ζ := by
  intro ε hε D hD
  filter_upwards [h (2 * ε) (by linarith) D hD] with n hn u
  refine (measureReal_mono fun ω hω => ?_).trans (hn u)
  have hω' : (n : ℝ) ^ ε * ζ n u ω < ξ n u ω := hω
  show (n : ℝ) ^ (2 * ε) * ζ n u ω ^ 2 < ξ n u ω ^ 2
  have hn0 : 0 ≤ (n : ℝ) ^ ε := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have e : (n : ℝ) ^ (2 * ε) = ((n : ℝ) ^ ε) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]; ring_nf
  rw [e, ← mul_pow]
  have h0 : 0 ≤ (n : ℝ) ^ ε * ζ n u ω := mul_nonneg hn0 (hζ n u ω)
  exact pow_lt_pow_left₀ hω' h0 (by norm_num)

variable {U : ℕ → Type*} {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {z : ∀ n, U n → ℂ}

omit [∀ n, IsProbabilityMeasure (μ n)] in
/-- Two events with high probability: their intersection has high probability. -/
theorem WHP.inter {Ξ₁ Ξ₂ : ∀ n, Set (Ω n)} (h₁ : WHP μ Ξ₁) (h₂ : WHP μ Ξ₂) :
    WHP μ fun n => Ξ₁ n ∩ Ξ₂ n := by
  intro D hD
  filter_upwards [h₁ (D + 1) (by linarith), h₂ (D + 1) (by linarith), two_mul_rpow_le (D := D)]
    with n h1 h2 h3
  rw [Set.compl_inter]
  exact (measureReal_union_le _ _).trans ((add_le_add h1 h2).trans h3)

theorem vectorEnergy_rv {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    vectorEnergy (rv x) = ∑ a, x a ^ 2 := by
  simp [vectorEnergy, rv, Complex.norm_real, sq_abs]

/-- `|J̃ x|² ≤ 2(1 + ‖A‖)² |x|² + 2 ‖W̃‖² Im ⟨x, J̃ x⟩/η` (Ward, `ward_full_half`). -/
theorem en_J_sq_le {pp nn : Type*} [Fintype pp] [Fintype nn] [DecidableEq pp] [DecidableEq nn]
    {B : Matrix pp pp ℝ} {A : Matrix nn nn ℝ} {z : ℂ} (hB : Bᵀ = B) (hA : Aᵀ = A)
    (hz : 0 < z.im) (Z : Matrix nn pp ℝ) (x : Idx pp nn → ℝ) :
    en (Jmat B A z Z *ᵥ rv x) ^ 2 ≤
      2 * (1 + ‖A.map Complex.ofReal‖) ^ 2 * vectorEnergy (rv x) +
        2 * ‖Wmat A Z‖ ^ 2 * ((rv x ⬝ᵥ (Jmat B A z Z *ᵥ rv x)).im / z.im) := by
  rw [en_sq]
  refine (ward_full_half hB hA hz Z x).trans ?_
  have h1 := norm_D0_le (p := pp) A
  have h0 := norm_nonneg (D0 A : Matrix (Idx pp nn) (Idx pp nn) ℂ)
  have hE := vectorEnergy_nonneg (rv x)
  have : ‖(D0 A : Matrix (Idx pp nn) (Idx pp nn) ℂ)‖ ^ 2 ≤ (1 + ‖A.map Complex.ofReal‖) ^ 2 :=
    pow_le_pow_left₀ h0 h1 2
  nlinarith

/-- `Σ_{i ∈ I₁} |J e_i|² ≤ 2(1 + ‖A‖)² p + 2‖W‖² n |m_n| / η` (Ward, summed over the first
block). -/
theorem sum_en_J_le {pp nn : Type*} [Fintype pp] [Fintype nn] [DecidableEq pp] [DecidableEq nn]
    {B : Matrix pp pp ℝ} {A : Matrix nn nn ℝ} {z : ℂ} (hB : Bᵀ = B) (hA : Aᵀ = A)
    (hz : 0 < z.im) (Z : Matrix nn pp ℝ) (hn : 0 < Fintype.card nn) :
    ∑ i : pp, en (Jmat B A z Z *ᵥ rv (Pi.single (lab1 i : Idx pp nn) (1 : ℝ))) ^ 2 ≤
      2 * (1 + ‖A.map Complex.ofReal‖) ^ 2 * Fintype.card pp +
        2 * ‖Wmat A Z‖ ^ 2 * (Fintype.card nn * ‖mn B A z Z‖ / z.im) := by
  have h1 : ∀ i : pp, en (Jmat B A z Z *ᵥ rv (Pi.single (lab1 i : Idx pp nn) (1 : ℝ))) ^ 2 ≤
      2 * (1 + ‖A.map Complex.ofReal‖) ^ 2 +
        2 * ‖Wmat A Z‖ ^ 2 * ((Jmat B A z Z (lab1 i) (lab1 i)).im / z.im) := by
    intro i
    have h := en_J_sq_le hB hA hz Z (Pi.single (lab1 i : Idx pp nn) (1 : ℝ))
    rw [vectorEnergy_rv, Finset.sum_eq_single (lab1 i) (fun b _ hb => by simp [hb]) (by simp),
      Pi.single_eq_same, one_pow, mul_one, entry_single] at h
    exact h
  refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  have htr : ∑ i : pp, (Jmat B A z Z (lab1 i) (lab1 i)).im / z.im =
      (Fintype.card nn * (mn B A z Z).im) / z.im := by
    rw [← Finset.sum_div]
    congr 1
    have hc : (Fintype.card nn : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have e : (Fintype.card nn : ℂ) * mn B A z Z = Matrix.trace (blk11 (Jmat B A z Z)) := by
      rw [mn, ninv, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
    rw [show (Fintype.card nn : ℝ) * (mn B A z Z).im =
      ((Fintype.card nn : ℂ) * mn B A z Z).im by simp, e, Matrix.trace, Complex.im_sum]
    rfl
  rw [htr]
  have hz0 := hz
  have him : (mn B A z Z).im ≤ ‖mn B A z Z‖ := Complex.im_le_norm _
  have hW := sq_nonneg ‖Wmat A Z‖
  have : Fintype.card nn * (mn B A z Z).im / z.im ≤ Fintype.card nn * ‖mn B A z Z‖ / z.im := by
    gcongr
  nlinarith [mul_comm (Fintype.card pp : ℝ) (2 * (1 + ‖A.map Complex.ofReal‖) ^ 2)]

/-- High probability norm closeness by n⁻², a norm bound for Zt, bounded anisotropic
forms of Jt, and the stated deterministic and height bounds imply anisotropic
resolvent difference of scale `1/(n²η)`. -/
theorem untrunc_aniso (Z Zt : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ) {K : ℝ} (hK : 1 ≤ K)
    (hB : ∀ n, (B n)ᵀ = B n) (hA : ∀ n, (A n)ᵀ = A n) (hAK : ∀ n, ‖(A n).map Complex.ofReal‖ ≤ K)
    (hz : ∀ n u, 0 < (z n u).im) (hη : ∀ (n : ℕ) u, (n : ℝ)⁻¹ ≤ (z n u).im)
    (hηK : ∀ n u, (z n u).im ≤ K)
    (hclose : WHP μ fun n => {ω | ‖(Z n ω - Zt n ω).map Complex.ofReal‖ ≤ (n : ℝ) ^ (-2 : ℝ)})
    (hnorm : WHP μ fun n => {ω | ‖(Zt n ω).map Complex.ofReal‖ ≤ K})
    (hJt : ODomMat μ (fun n u ω => Jmat (B n) (A n) (z n u) (Zt n ω)) (fun _ _ _ => K)) :
    ODomMat μ (fun n u ω => Jmat (B n) (A n) (z n u) (Z n ω) - Jmat (B n) (A n) (z n u) (Zt n ω))
      (fun n u _ => ((n : ℝ) ^ 2 * (z n u).im)⁻¹) := by
  have hK0 : 0 < K := by linarith
  set Cw : ℝ := 1 + (1 + K ^ 2) * K ^ 2
  set Cw' : ℝ := 1 + (1 + K ^ 2) * (K + 1) ^ 2
  set C1 : ℝ := 2 + K + Cw'
  set C2 : ℝ := 2 * (1 + K) ^ 2 * K + 2 * Cw * K
  have hCw : 0 ≤ Cw := by positivity
  have hCw' : 0 ≤ Cw' := by positivity
  have hC1 : 0 ≤ C1 := by positivity
  have hC2 : 0 ≤ C2 := by positivity
  -- `|J̃ x| ≺ √(C₂/η) |x|`, for either vector of the index
  have hen : ∀ f : ∀ n, (U n × (Ix p n → ℝ) × (Ix p n → ℝ)) → (Ix p n → ℝ),
      SDom μ (U := fun n => U n × (Ix p n → ℝ) × (Ix p n → ℝ))
        (fun n v ω => en (Jmat (B n) (A n) (z n v.1) (Zt n ω) *ᵥ rv (f n v)))
        (fun n v _ => √(C2 * (z n v.1).im⁻¹) * √(∑ a, f n v a ^ 2)) := by
    intro f
    have hT := hJt.comp (U' := fun n => U n × (Ix p n → ℝ) × (Ix p n → ℝ))
      (fun n v => (v.1, f n v, f n v))
    refine SDom.of_sq (fun _ _ _ => by positivity) ?_
    refine SDom.whp_trans hnorm (ζ := fun n v ω => 2 * (1 + K) ^ 2 * ∑ a, f n v a ^ 2 +
        2 * Cw * (z n v.1).im⁻¹ * ‖rv (f n v) ⬝ᵥ
          (Jmat (B n) (A n) (z n v.1) (Zt n ω) *ᵥ rv (f n v))‖)
      (fun n v ω => by
        have := hz n v.1
        positivity) (fun n v ω hω => ?_) ?_
    · have h1 := en_J_sq_le (hB n) (hA n) (hz n v.1) (Zt n ω) (f n v)
      have hW := norm_W_sq_le (p := Fin (p n)) (A n) (Zt n ω)
      have hZ : ‖(Zt n ω).map Complex.ofReal‖ ≤ K := hω
      have hWC : ‖Wmat (A n) (Zt n ω)‖ ^ 2 ≤ Cw := by
        refine hW.trans ?_
        have h2 : ‖(A n).map Complex.ofReal‖ ^ 2 ≤ K ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hAK n) 2
        have h3 : ‖(Zt n ω).map Complex.ofReal‖ ^ 2 ≤ K ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hZ 2
        have := sq_nonneg ‖(Zt n ω).map Complex.ofReal‖
        simp only [Cw]; nlinarith
      have hA2 : (1 + ‖(A n).map Complex.ofReal‖) ^ 2 ≤ (1 + K) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith [hAK n]) 2
      have hIm : (rv (f n v) ⬝ᵥ (Jmat (B n) (A n) (z n v.1) (Zt n ω) *ᵥ rv (f n v))).im ≤
          ‖rv (f n v) ⬝ᵥ (Jmat (B n) (A n) (z n v.1) (Zt n ω) *ᵥ rv (f n v))‖ :=
        Complex.im_le_norm _
      have hη0 := hz n v.1
      rw [vectorEnergy_rv] at h1
      have hE := Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) => sq_nonneg (f n v a)
      have hN := norm_nonneg (rv (f n v) ⬝ᵥ (Jmat (B n) (A n) (z n v.1) (Zt n ω) *ᵥ rv (f n v)))
      have hWn := sq_nonneg ‖Wmat (A n) (Zt n ω)‖
      have hi : 0 < (z n v.1).im⁻¹ := inv_pos.mpr hη0
      have k1 : (1 + ‖(A n).map Complex.ofReal‖) ^ 2 * ∑ a, f n v a ^ 2 ≤
          (1 + K) ^ 2 * ∑ a, f n v a ^ 2 := mul_le_mul_of_nonneg_right hA2 hE
      have k2 : ‖Wmat (A n) (Zt n ω)‖ ^ 2 *
          ((rv (f n v) ⬝ᵥ (Jmat (B n) (A n) (z n v.1) (Zt n ω) *ᵥ rv (f n v))).im / (z n v.1).im) ≤
          Cw * (z n v.1).im⁻¹ *
            ‖rv (f n v) ⬝ᵥ (Jmat (B n) (A n) (z n v.1) (Zt n ω) *ᵥ rv (f n v))‖ := by
        rw [div_eq_mul_inv]
        rcases le_or_gt 0 ((rv (f n v) ⬝ᵥ
            (Jmat (B n) (A n) (z n v.1) (Zt n ω) *ᵥ rv (f n v))).im) with h0 | h0
        · calc ‖Wmat (A n) (Zt n ω)‖ ^ 2 *
                ((rv (f n v) ⬝ᵥ (Jmat (B n) (A n) (z n v.1) (Zt n ω) *ᵥ rv (f n v))).im *
                  (z n v.1).im⁻¹)
              ≤ Cw * (‖rv (f n v) ⬝ᵥ (Jmat (B n) (A n) (z n v.1) (Zt n ω) *ᵥ rv (f n v))‖ *
                  (z n v.1).im⁻¹) :=
                mul_le_mul hWC (mul_le_mul_of_nonneg_right hIm hi.le) (mul_nonneg h0 hi.le) hCw
            _ = _ := by ring
        · have h5 : ‖Wmat (A n) (Zt n ω)‖ ^ 2 *
              ((rv (f n v) ⬝ᵥ (Jmat (B n) (A n) (z n v.1) (Zt n ω) *ᵥ rv (f n v))).im *
                (z n v.1).im⁻¹) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hWn (mul_nonpos_of_nonpos_of_nonneg h0.le hi.le)
          have h6 : 0 ≤ Cw * (z n v.1).im⁻¹ *
              ‖rv (f n v) ⬝ᵥ (Jmat (B n) (A n) (z n v.1) (Zt n ω) *ᵥ rv (f n v))‖ := by positivity
          linarith
      linarith
    · have hT' := hT.det_mul (fun n v => 2 * Cw * (z n v.1).im⁻¹) (fun n v => by
        have := hz n v.1; positivity)
      have hS := (SDom.of_le (μ := μ) (U := fun n => U n × (Ix p n → ℝ) × (Ix p n → ℝ))
        (ξ := fun n v (_ : Ω n) => 2 * (1 + K) ^ 2 * ∑ a, f n v a ^ 2)
        (ζ := fun n v (_ : Ω n) => 2 * (1 + K) ^ 2 * ∑ a, f n v a ^ 2)
        (fun n v ω => by positivity) (fun _ _ _ => le_rfl)).add hT'
      refine hS.mono_right fun n v ω => ?_
      have hη0 := hz n v.1
      have hi : 1 ≤ K * (z n v.1).im⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hη0]; linarith [hηK n v.1]
      have hE := Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) => sq_nonneg (f n v a)
      have e1 : √(∑ a, f n v a ^ 2) * √(∑ a, f n v a ^ 2) = ∑ a, f n v a ^ 2 :=
        Real.mul_self_sqrt hE
      have e2 : (√(C2 * (z n v.1).im⁻¹) * √(∑ a, f n v a ^ 2)) ^ 2 =
          C2 * (z n v.1).im⁻¹ * ∑ a, f n v a ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hE]
      show 2 * (1 + K) ^ 2 * ∑ a, f n v a ^ 2 +
          2 * Cw * (z n v.1).im⁻¹ * (K * (√(∑ a, f n v a ^ 2) * √(∑ a, f n v a ^ 2))) ≤
        (√(C2 * (z n v.1).im⁻¹) * √(∑ a, f n v a ^ 2)) ^ 2
      rw [e1, e2]
      simp only [C2]
      have hc : 0 ≤ 2 * (1 + K) ^ 2 * ∑ a, f n v a ^ 2 := by positivity
      nlinarith
  -- the product
  have hprod := SDom.mul (fun _ _ _ => en_nonneg _) (fun n v _ => by positivity)
    (hen fun n v => v.2.1) (hen fun n v => v.2.2)
  -- the event, and the conclusion
  unfold ODomMat
  refine SDom.of_const_mul (C1 * C2) (fun n v _ => by
    have := hz n v.1
    positivity) ?_
  refine SDom.whp_trans (hclose.inter hnorm)
    (ζ := fun n v ω => C1 * ((n : ℝ) ^ 2)⁻¹ *
      (en (Jmat (B n) (A n) (z n v.1) (Zt n ω) *ᵥ rv v.2.1) *
        en (Jmat (B n) (A n) (z n v.1) (Zt n ω) *ᵥ rv v.2.2)))
    (fun n v ω => mul_nonneg (by positivity) (mul_nonneg (en_nonneg _) (en_nonneg _)))
    (fun n v ω hω => ?_) ?_
  · obtain ⟨hc, hZt⟩ := hω
    have hc' : ‖(Z n ω - Zt n ω).map Complex.ofReal‖ ≤ (n : ℝ) ^ (-2 : ℝ) := hc
    have hZt' : ‖(Zt n ω).map Complex.ofReal‖ ≤ K := hZt
    have hδ0 : 0 ≤ (n : ℝ) ^ (-2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    have hb := untrunc_bilinear (hB n) (hA n) (hz n v.1) (Z n ω) (Zt n ω) hδ0 hc' v.2.1 v.2.2
    have hee := mul_nonneg (en_nonneg (Jmat (B n) (A n) (z n v.1) (Zt n ω) *ᵥ rv v.2.1))
      (en_nonneg (Jmat (B n) (A n) (z n v.1) (Zt n ω) *ᵥ rv v.2.2))
    refine hb.trans (mul_le_mul_of_nonneg_right ?_ hee)
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      have : ((0 : ℕ) : ℝ) ^ (-2 : ℝ) = 0 := by
        rw [Nat.cast_zero, Real.zero_rpow (by norm_num)]
      rw [this]; simp
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hn0 : (0 : ℝ) < n := by linarith
      have hδ : (n : ℝ) ^ (-2 : ℝ) = ((n : ℝ) ^ 2)⁻¹ := by
        rw [Real.rpow_neg (Nat.cast_nonneg n)]; norm_cast
      rw [hδ]
      -- `‖J‖ ≤ (1 + K) + C_w' n`
      have hZ : ‖(Z n ω).map Complex.ofReal‖ ≤ K + 1 := by
        have e : (Z n ω).map Complex.ofReal =
            (Z n ω - Zt n ω).map Complex.ofReal + (Zt n ω).map Complex.ofReal := by
          ext a b; simp
        rw [e]
        refine (norm_add_le _ _).trans ?_
        have : (n : ℝ) ^ (-2 : ℝ) ≤ 1 := by
          rw [hδ]; exact inv_le_one_of_one_le₀ (by nlinarith)
        linarith
      have hW := norm_W_sq_le (p := Fin (p n)) (A n) (Z n ω)
      have hWC : ‖Wmat (A n) (Z n ω)‖ ^ 2 ≤ Cw' := by
        refine hW.trans ?_
        have h2 : ‖(A n).map Complex.ofReal‖ ^ 2 ≤ K ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hAK n) 2
        have h3 : ‖(Z n ω).map Complex.ofReal‖ ^ 2 ≤ (K + 1) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hZ 2
        have := sq_nonneg ‖(Z n ω).map Complex.ofReal‖
        simp only [Cw']; nlinarith
      have hJn := norm_J_le (hB n) (hA n) (hz n v.1) (Z n ω)
      have hD0 := norm_D0_le (p := Fin (p n)) (A n)
      have hη0 := hz n v.1
      have hinv : (z n v.1).im⁻¹ ≤ n := by
        have := hη n v.1
        rw [inv_le_comm₀ hη0 hn0]; exact this
      have hJ : ‖Jmat (B n) (A n) (z n v.1) (Z n ω)‖ ≤ (1 + K) + Cw' * n := by
        refine hJn.trans ?_
        have h1 : ‖Wmat (A n) (Z n ω)‖ ^ 2 / (z n v.1).im ≤ Cw' * n := by
          rw [div_eq_mul_inv]
          exact mul_le_mul hWC hinv (inv_nonneg.mpr hη0.le) hCw'
        linarith [hAK n]
      have hJ0 := norm_nonneg (Jmat (B n) (A n) (z n v.1) (Z n ω))
      have hi2 : 0 < ((n : ℝ) ^ 2)⁻¹ := by positivity
      have h4 : ‖Jmat (B n) (A n) (z n v.1) (Z n ω)‖ * ((n : ℝ) ^ 2)⁻¹ ≤ C1 - 1 := by
        rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
        have hn2 : (n : ℝ) ≤ n ^ 2 := by nlinarith
        have h1n : (1 : ℝ) ≤ n ^ 2 := by nlinarith
        have : (1 + K) + Cw' * n ≤ (C1 - 1) * n ^ 2 :=
          calc (1 + K) + Cw' * n ≤ (1 + K) * n ^ 2 + Cw' * n ^ 2 :=
                add_le_add (le_mul_of_one_le_right (by linarith) h1n)
                  (mul_le_mul_of_nonneg_left hn2 hCw')
            _ = (C1 - 1) * n ^ 2 := by simp only [C1]; ring
        linarith
      nlinarith
  · have h := hprod.det_mul (fun n _ => C1 * ((n : ℝ) ^ 2)⁻¹) (fun n _ => by positivity)
    refine h.mono_right fun n v ω => le_of_eq ?_
    have hη0 := hz n v.1
    have hx := Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) => sq_nonneg (v.2.1 a)
    have hy := Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) => sq_nonneg (v.2.2 a)
    have e : √(C2 * (z n v.1).im⁻¹) * √(C2 * (z n v.1).im⁻¹) = C2 * (z n v.1).im⁻¹ :=
      Real.mul_self_sqrt (by positivity)
    calc C1 * ((n : ℝ) ^ 2)⁻¹ * (√(C2 * (z n v.1).im⁻¹) * √(∑ a, v.2.1 a ^ 2) *
          (√(C2 * (z n v.1).im⁻¹) * √(∑ a, v.2.2 a ^ 2)))
        = C1 * ((n : ℝ) ^ 2)⁻¹ * ((√(C2 * (z n v.1).im⁻¹) * √(C2 * (z n v.1).im⁻¹)) *
            (√(∑ a, v.2.1 a ^ 2) * √(∑ a, v.2.2 a ^ 2))) := by ring
      _ = _ := by rw [e]; simp only [mul_inv]; ring

/-- On the event `‖Z - Z̃‖ ≤ n⁻²`, `‖Z̃‖ ≤ K`, with `‖A‖ ≤ K` and `η ≥ n⁻¹`:
`1 + ‖J‖ n⁻² ≤ 2 + K + C_w'`, `C_w' = 1 + (1 + K²)(K + 1)²`. -/
theorem J_factor_le {pp nn : Type*} [Fintype pp] [Fintype nn] [DecidableEq pp] [DecidableEq nn]
    {B : Matrix pp pp ℝ} {A : Matrix nn nn ℝ} {z : ℂ} (hB : Bᵀ = B) (hA : Aᵀ = A)
    (hz : 0 < z.im) {K : ℝ} (hK : 1 ≤ K) (hAK : ‖A.map Complex.ofReal‖ ≤ K) {n : ℕ} (hn : 1 ≤ n)
    (hη : (n : ℝ)⁻¹ ≤ z.im) (Z Zt : Matrix nn pp ℝ)
    (hc : ‖(Z - Zt).map Complex.ofReal‖ ≤ (n : ℝ) ^ (-2 : ℝ))
    (hZt : ‖Zt.map Complex.ofReal‖ ≤ K) :
    1 + ‖Jmat B A z Z‖ * ((n : ℝ) ^ 2)⁻¹ ≤ 2 + K + (1 + (1 + K ^ 2) * (K + 1) ^ 2) := by
  set Cw' : ℝ := 1 + (1 + K ^ 2) * (K + 1) ^ 2
  have hCw' : 0 ≤ Cw' := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hδ : (n : ℝ) ^ (-2 : ℝ) = ((n : ℝ) ^ 2)⁻¹ := by
    rw [Real.rpow_neg (Nat.cast_nonneg n)]; norm_cast
  have hZ : ‖Z.map Complex.ofReal‖ ≤ K + 1 := by
    have e : Z.map Complex.ofReal = (Z - Zt).map Complex.ofReal + Zt.map Complex.ofReal := by
      ext a b; simp
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have : (n : ℝ) ^ (-2 : ℝ) ≤ 1 := by
      rw [hδ]; exact inv_le_one_of_one_le₀ (by nlinarith)
    linarith
  have hW := norm_W_sq_le (p := pp) A Z
  have hWC : ‖Wmat A Z‖ ^ 2 ≤ Cw' := by
    refine hW.trans ?_
    have h2 : ‖A.map Complex.ofReal‖ ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hAK 2
    have h3 : ‖Z.map Complex.ofReal‖ ^ 2 ≤ (K + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hZ 2
    have := sq_nonneg ‖Z.map Complex.ofReal‖
    simp only [Cw']; nlinarith
  have hJn := norm_J_le hB hA hz Z
  have hD0 := norm_D0_le (p := pp) A
  have hinv : z.im⁻¹ ≤ n := by rw [inv_le_comm₀ hz hn0]; exact hη
  have hJ : ‖Jmat B A z Z‖ ≤ (1 + K) + Cw' * n := by
    refine hJn.trans ?_
    have h1 : ‖Wmat A Z‖ ^ 2 / z.im ≤ Cw' * n := by
      rw [div_eq_mul_inv]; exact mul_le_mul hWC hinv (inv_nonneg.mpr hz.le) hCw'
    linarith
  have hn2 : (n : ℝ) ≤ n ^ 2 := by nlinarith
  have h1n : (1 : ℝ) ≤ n ^ 2 := by nlinarith
  rw [← div_eq_mul_inv]
  have : ‖Jmat B A z Z‖ / n ^ 2 ≤ 1 + K + Cw' := by
    rw [div_le_iff₀ (by positivity)]
    calc ‖Jmat B A z Z‖ ≤ (1 + K) + Cw' * n := hJ
      _ ≤ (1 + K) * n ^ 2 + Cw' * n ^ 2 :=
          add_le_add (le_mul_of_one_le_right (by linarith) h1n) (mul_le_mul_of_nonneg_left hn2 hCw')
      _ = (1 + K + Cw') * n ^ 2 := by ring
  linarith

/-- High probability norm closeness by n⁻², a norm bound for Zt, stochastic boundedness
of its empirical transform, and the stated deterministic and height bounds imply
averaged transform difference of scale `1/(n²η)`. -/
theorem untrunc_avg_sdom (Z Zt : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ) {K : ℝ} (hK : 1 ≤ K)
    (hB : ∀ n, (B n)ᵀ = B n) (hA : ∀ n, (A n)ᵀ = A n) (hAK : ∀ n, ‖(A n).map Complex.ofReal‖ ≤ K)
    (hz : ∀ n u, 0 < (z n u).im) (hη : ∀ (n : ℕ) u, (n : ℝ)⁻¹ ≤ (z n u).im)
    (hηK : ∀ n u, (z n u).im ≤ K) (hp : ∀ n : ℕ, (p n : ℝ) ≤ K * n)
    (hclose : WHP μ fun n => {ω | ‖(Z n ω - Zt n ω).map Complex.ofReal‖ ≤ (n : ℝ) ^ (-2 : ℝ)})
    (hnorm : WHP μ fun n => {ω | ‖(Zt n ω).map Complex.ofReal‖ ≤ K})
    (hmt : SDom μ (fun n u ω => ‖mn (B n) (A n) (z n u) (Zt n ω)‖) (fun _ _ _ => K)) :
    SDom μ (fun n u ω => ‖mn (B n) (A n) (z n u) (Z n ω) - mn (B n) (A n) (z n u) (Zt n ω)‖)
      (fun n u _ => ((n : ℝ) ^ 2 * (z n u).im)⁻¹) := by
  have hK0 : 0 < K := by linarith
  set Cw : ℝ := 1 + (1 + K ^ 2) * K ^ 2
  set C1 : ℝ := 2 + K + (1 + (1 + K ^ 2) * (K + 1) ^ 2)
  set C3 : ℝ := 2 * (1 + K) ^ 2 * K * K + 2 * Cw * K
  have hCw : 0 ≤ Cw := by positivity
  have hC1 : 0 ≤ C1 := by positivity
  have hC3 : 0 ≤ C3 := by positivity
  refine SDom.of_const_mul (C1 * C3) (fun n u _ => by
    have := hz n u
    positivity) ?_
  refine SDom.whp_trans (hclose.inter hnorm)
    (ζ := fun n u ω => C1 * ((n : ℝ) ^ 2)⁻¹ * (2 * (1 + K) ^ 2 * K +
      2 * Cw * (z n u).im⁻¹ * ‖mn (B n) (A n) (z n u) (Zt n ω)‖))
    (fun n u ω => by
      have := hz n u
      positivity) (fun n u ω hω => ?_) ?_
  · obtain ⟨hc, hZt⟩ := hω
    have hc' : ‖(Z n ω - Zt n ω).map Complex.ofReal‖ ≤ (n : ℝ) ^ (-2 : ℝ) := hc
    have hZt' : ‖(Zt n ω).map Complex.ofReal‖ ≤ K := hZt
    have hζ0 : 0 ≤ C1 * ((n : ℝ) ^ 2)⁻¹ * (2 * (1 + K) ^ 2 * K +
        2 * Cw * (z n u).im⁻¹ * ‖mn (B n) (A n) (z n u) (Zt n ω)‖) := by
      have := hz n u
      positivity
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      have e : ∀ M : Matrix (Fin 0) (Fin (p 0)) ℝ, mn (B 0) (A 0) (z 0 u) M = 0 := fun M => by
        simp [mn, ninv]
      have h0 : ‖mn (B 0) (A 0) (z 0 u) (Z 0 ω) - mn (B 0) (A 0) (z 0 u) (Zt 0 ω)‖ = 0 := by
        rw [e (Z 0 ω), e (Zt 0 ω), sub_zero, norm_zero]
      rw [h0]; exact hζ0
    · have hδ0 : 0 ≤ (n : ℝ) ^ (-2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
      have hδ : (n : ℝ) ^ (-2 : ℝ) = ((n : ℝ) ^ 2)⁻¹ := by
        rw [Real.rpow_neg (Nat.cast_nonneg n)]; norm_cast
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have ha := untrunc_avg (hB n) (hA n) (hz n u) (Z n ω) (Zt n ω) hδ0 hc'
      have hf := J_factor_le (hB n) (hA n) (hz n u) hK (hAK n) hn (hη n u) (Z n ω) (Zt n ω) hc' hZt'
      have hs := sum_en_J_le (hB n) (hA n) (hz n u) (Zt n ω)
        (by simp only [Fintype.card_fin]; exact hn)
      have hW := norm_W_sq_le (p := Fin (p n)) (A n) (Zt n ω)
      have hWC : ‖Wmat (A n) (Zt n ω)‖ ^ 2 ≤ Cw := by
        refine hW.trans ?_
        have h2 : ‖(A n).map Complex.ofReal‖ ^ 2 ≤ K ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hAK n) 2
        have h3 : ‖(Zt n ω).map Complex.ofReal‖ ^ 2 ≤ K ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hZt' 2
        have := sq_nonneg ‖(Zt n ω).map Complex.ofReal‖
        simp only [Cw]; nlinarith
      have hA2 : (1 + ‖(A n).map Complex.ofReal‖) ^ 2 ≤ (1 + K) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith [hAK n]) 2
      simp only [Fintype.card_fin] at ha hs
      rw [hδ] at ha
      set S := ∑ i : Fin (p n), en (Jmat (B n) (A n) (z n u) (Zt n ω) *ᵥ
        rv (Pi.single (lab1 i : Idx (Fin (p n)) (Fin n)) (1 : ℝ))) ^ 2
      have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
      set mt := ‖mn (B n) (A n) (z n u) (Zt n ω)‖
      have hmt0 : 0 ≤ mt := norm_nonneg _
      have hη0 := hz n u
      -- `n⁻¹ S ≤ 2(1+K)²K + 2 C_w η⁻¹ |m̃|`
      have hSn : (n : ℝ)⁻¹ * S ≤ 2 * (1 + K) ^ 2 * K + 2 * Cw * (z n u).im⁻¹ * mt := by
        rw [inv_mul_le_iff₀ hn0]
        refine hs.trans ?_
        have h1 : 2 * (1 + ‖(A n).map Complex.ofReal‖) ^ 2 * (p n : ℝ) ≤
            n * (2 * (1 + K) ^ 2 * K) := by
          have := hp n
          have : (1 + ‖(A n).map Complex.ofReal‖) ^ 2 * (p n : ℝ) ≤ (1 + K) ^ 2 * (K * n) :=
            mul_le_mul hA2 this (Nat.cast_nonneg _) (by positivity)
          nlinarith
        have h2 : 2 * ‖Wmat (A n) (Zt n ω)‖ ^ 2 * (n * mt / (z n u).im) ≤
            n * (2 * Cw * (z n u).im⁻¹ * mt) := by
          rw [div_eq_mul_inv]
          have : ‖Wmat (A n) (Zt n ω)‖ ^ 2 * (n * mt * (z n u).im⁻¹) ≤
              Cw * (n * mt * (z n u).im⁻¹) :=
            mul_le_mul_of_nonneg_right hWC (by positivity)
          nlinarith
        linarith
      have hJ0 := norm_nonneg (Jmat (B n) (A n) (z n u) (Z n ω))
      calc ‖mn (B n) (A n) (z n u) (Z n ω) - mn (B n) (A n) (z n u) (Zt n ω)‖
          ≤ (n : ℝ)⁻¹ * ((1 + ‖Jmat (B n) (A n) (z n u) (Z n ω)‖ * ((n : ℝ) ^ 2)⁻¹) *
              ((n : ℝ) ^ 2)⁻¹ * S) := ha
        _ = (1 + ‖Jmat (B n) (A n) (z n u) (Z n ω)‖ * ((n : ℝ) ^ 2)⁻¹) * ((n : ℝ) ^ 2)⁻¹ *
              ((n : ℝ)⁻¹ * S) := by ring
        _ ≤ C1 * ((n : ℝ) ^ 2)⁻¹ * (2 * (1 + K) ^ 2 * K + 2 * Cw * (z n u).im⁻¹ * mt) := by
            gcongr
  · have h1 := (hmt.det_mul (fun n u => 2 * Cw * (z n u).im⁻¹) (fun n u => by
      have := hz n u; positivity))
    have h2 := (SDom.of_le (μ := μ) (U := U) (ξ := fun n u (_ : Ω n) => 2 * (1 + K) ^ 2 * K)
      (ζ := fun n u (_ : Ω n) => 2 * (1 + K) ^ 2 * K) (fun _ _ _ => by positivity)
      (fun _ _ _ => le_rfl)).add h1
    have h3 := h2.det_mul (fun n _ => C1 * ((n : ℝ) ^ 2)⁻¹) (fun n _ => by positivity)
    refine h3.mono_right fun n u ω => ?_
    have hη0 := hz n u
    have hi : 1 ≤ K * (z n u).im⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hη0]; linarith [hηK n u]
    show C1 * ((n : ℝ) ^ 2)⁻¹ * (2 * (1 + K) ^ 2 * K + 2 * Cw * (z n u).im⁻¹ * K) ≤
      C1 * C3 * ((n : ℝ) ^ 2 * (z n u).im)⁻¹
    rw [mul_inv]
    have hb : 2 * (1 + K) ^ 2 * K + 2 * Cw * (z n u).im⁻¹ * K ≤ C3 * (z n u).im⁻¹ := by
      simp only [C3]
      have : 2 * (1 + K) ^ 2 * K ≤ 2 * (1 + K) ^ 2 * K * (K * (z n u).im⁻¹) :=
        le_mul_of_one_le_right (by positivity) hi
      nlinarith
    calc C1 * ((n : ℝ) ^ 2)⁻¹ * (2 * (1 + K) ^ 2 * K + 2 * Cw * (z n u).im⁻¹ * K)
        ≤ C1 * ((n : ℝ) ^ 2)⁻¹ * (C3 * (z n u).im⁻¹) := by gcongr
      _ = _ := by ring

/-- The bilinear forms of a sum: `K₁ + K₂ = O_≺(ζ₁ + ζ₂)`. -/
theorem ODomMat.add {U : ℕ → Type*} {I : ℕ → Type*} [∀ n, Fintype (I n)]
    {K₁ K₂ : ∀ n, U n → Ω n → Matrix (I n) (I n) ℂ} {ζ₁ ζ₂ : ∀ n, U n → Ω n → ℝ}
    (h₁ : ODomMat μ K₁ ζ₁) (h₂ : ODomMat μ K₂ ζ₂) :
    ODomMat μ (fun n u ω => K₁ n u ω + K₂ n u ω) (fun n u ω => ζ₁ n u ω + ζ₂ n u ω) := by
  unfold ODomMat at *
  refine ((h₁.add h₂).mono_left fun n v ω => ?_).mono_right fun n v ω => le_of_eq ?_
  · rw [Matrix.add_mulVec, dotProduct_add]
    exact norm_add_le _ _
  · ring

/-- If `ξ ≺ n^ε ζ` for every positive ε, then `ξ ≺ ζ`. -/
theorem SDom.of_forall_rpow {U : ℕ → Type*} {ξ ζ : ∀ n, U n → Ω n → ℝ}
    (h : ∀ ε' : ℝ, 0 < ε' → SDom μ ξ (fun n u ω => (n : ℝ) ^ ε' * ζ n u ω)) : SDom μ ξ ζ := by
  intro ε hε D hD
  filter_upwards [h (ε / 2) (by linarith) (ε / 2) (by linarith) D hD] with n hn u
  refine (measureReal_mono fun ω hω => ?_).trans (hn u)
  have hω' : (n : ℝ) ^ ε * ζ n u ω < ξ n u ω := hω
  show (n : ℝ) ^ (ε / 2) * ((n : ℝ) ^ (ε / 2) * ζ n u ω) < ξ n u ω
  rw [← mul_assoc, ← Real.rpow_add' (Nat.cast_nonneg n) (by linarith)]
  rwa [show ε / 2 + ε / 2 = ε by ring]

/-- Approximation by resolvents with error scale `n^ε χ + Ψ` for every positive ε
and approximation difference scale `1/(n²η) ≤ Ψ` gives anisotropic scale χ + Ψ. -/
theorem untrunc_transfer_aniso {U : ℕ → Type*} {I : ℕ → Type*} [∀ n, Fintype (I n)]
    (J : ∀ n, U n → Ω n → Matrix (I n) (I n) ℂ) (Pi : ∀ n, U n → Matrix (I n) (I n) ℂ)
    (χ : ℕ → ℝ) (Ψ η : ∀ n, U n → ℝ) (hχ : ∀ n, 0 ≤ χ n) (hΨ : ∀ n u, 0 ≤ Ψ n u)
    (hΨη : ∀ (n : ℕ) u, ((n : ℝ) ^ 2 * η n u)⁻¹ ≤ Ψ n u)
    (hcor : ∀ ε : ℝ, 0 < ε → ∃ Jt : ∀ n, U n → Ω n → Matrix (I n) (I n) ℂ,
      ODomMat μ (fun n u ω => Jt n u ω - Pi n u)
          (fun n u _ => (n : ℝ) ^ ε * χ n + Ψ n u) ∧
        ODomMat μ (fun n u ω => J n u ω - Jt n u ω) (fun n u _ => ((n : ℝ) ^ 2 * η n u)⁻¹)) :
    ODomMat μ (fun n u ω => J n u ω - Pi n u) (fun n u _ => χ n + Ψ n u) := by
  unfold ODomMat
  refine SDom.of_forall_rpow fun ε hε => ?_
  obtain ⟨Jt, h1, h2⟩ := hcor ε hε
  have h := h2.add h1
  unfold ODomMat at h
  refine SDom.of_const_mul 2 (fun n v ω => by
    have := hχ n; have := hΨ n v.1; positivity) ?_
  refine (h.mono_left fun n v ω => le_of_eq ?_).mono_right_ev ?_
  · simp only [sub_add_sub_cancel]
  · filter_upwards [eventually_one_le_natCast] with n hn v ω
    have h1n : (1 : ℝ) ≤ (n : ℝ) ^ ε := Real.one_le_rpow hn hε.le
    have hx := Real.sqrt_nonneg (∑ a, v.2.1 a ^ 2)
    have hy := Real.sqrt_nonneg (∑ a, v.2.2 a ^ 2)
    have hxy := mul_nonneg hx hy
    have hc := hχ n
    have hΨ0 := hΨ n v.1
    have hη' := hΨη n v.1
    have hΨn : Ψ n v.1 ≤ Ψ n v.1 * (n : ℝ) ^ ε := le_mul_of_one_le_right hΨ0 h1n
    have hcn : 0 ≤ (n : ℝ) ^ ε * χ n := mul_nonneg (by linarith) hc
    have key : ((n : ℝ) ^ 2 * η n v.1)⁻¹ + ((n : ℝ) ^ ε * χ n + Ψ n v.1) ≤
        2 * ((n : ℝ) ^ ε * (χ n + Ψ n v.1)) := by nlinarith
    show (((n : ℝ) ^ 2 * η n v.1)⁻¹ + ((n : ℝ) ^ ε * χ n + Ψ n v.1)) *
        (√(∑ a, v.2.1 a ^ 2) * √(∑ a, v.2.2 a ^ 2)) ≤
      2 * ((n : ℝ) ^ ε * ((χ n + Ψ n v.1) *
        (√(∑ a, v.2.1 a ^ 2) * √(∑ a, v.2.2 a ^ 2))))
    calc (((n : ℝ) ^ 2 * η n v.1)⁻¹ + ((n : ℝ) ^ ε * χ n + Ψ n v.1)) *
          (√(∑ a, v.2.1 a ^ 2) * √(∑ a, v.2.2 a ^ 2))
        ≤ (2 * ((n : ℝ) ^ ε * (χ n + Ψ n v.1))) *
          (√(∑ a, v.2.1 a ^ 2) * √(∑ a, v.2.2 a ^ 2)) := mul_le_mul_of_nonneg_right key hxy
      _ = _ := by ring

/-- **The averaged transfer**: if for every `ε > 0` some `m̃` has `|m̃ - m| ≺ c n^ε ζ` and
`|m_n - m̃| ≺ 1/(n²η)`, and `1/(n²η) ≤ ζ`, then `|m_n - m| ≺ ζ`. -/
theorem untrunc_transfer_avg {U : ℕ → Type*} (mN : ∀ n, U n → Ω n → ℂ) (m : ∀ n, U n → ℂ)
    (ζ η : ∀ n, U n → ℝ) (hζ : ∀ n u, 0 ≤ ζ n u)
    (hζη : ∀ (n : ℕ) u, ((n : ℝ) ^ 2 * η n u)⁻¹ ≤ ζ n u) {c : ℝ}
    (hcor : ∀ ε : ℝ, 0 < ε → ∃ mt : ∀ n, U n → Ω n → ℂ,
      SDom μ (fun n u ω => ‖mt n u ω - m n u‖) (fun n u _ => c * (n : ℝ) ^ ε * ζ n u) ∧
        SDom μ (fun n u ω => ‖mN n u ω - mt n u ω‖) (fun n u _ => ((n : ℝ) ^ 2 * η n u)⁻¹)) :
    SDom μ (fun n u ω => ‖mN n u ω - m n u‖) (fun n u _ => ζ n u) := by
  refine SDom.of_forall_rpow fun ε hε => ?_
  obtain ⟨mt, h1, h2⟩ := hcor ε hε
  refine SDom.of_const_mul (c + 1) (fun n u ω => by
    have := hζ n u
    positivity) ?_
  refine ((h2.add h1).mono_left fun n u ω => ?_).mono_right_ev ?_
  · have e : mN n u ω - m n u = (mN n u ω - mt n u ω) + (mt n u ω - m n u) := by ring
    rw [e]; exact norm_add_le _ _
  · filter_upwards [eventually_one_le_natCast] with n hn u ω
    have h1n : (1 : ℝ) ≤ (n : ℝ) ^ ε := Real.one_le_rpow hn hε.le
    have hz := hζ n u
    have hzn : ζ n u ≤ (n : ℝ) ^ ε * ζ n u := le_mul_of_one_le_left hz h1n
    have := hζη n u
    show ((n : ℝ) ^ 2 * η n u)⁻¹ + c * (n : ℝ) ^ ε * ζ n u ≤ (c + 1) * ((n : ℝ) ^ ε * ζ n u)
    nlinarith

end Prob

section Apply
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {U : ℕ → Type*} {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {z : ∀ n, U n → ℂ}

/-- `Ψ_av` grows at most by `t²` when `χ` is replaced by `tχ`, `t ≥ 1`. -/
theorem PsiAv_scale (κE : ∀ n, U n → ℝ) (χ : ℕ → ℝ) (t : ℕ → ℝ) {n : ℕ} (u : U n)
    (hχ : 0 ≤ χ n) (ht : 1 ≤ t n) (hz : 0 ≤ (z n u).im) :
    PsiAv z κE (fun n => t n * χ n) n u ≤ t n ^ 2 * PsiAv z κE χ n u := by
  unfold PsiAv
  have hs := Real.sqrt_nonneg (κE n u + (z n u).im)
  have hi : 0 ≤ ((n : ℝ) * (z n u).im)⁻¹ := by positivity
  have h1 : (t n * χ n) ^ 2 / (√(κE n u + (z n u).im) + t n * χ n) ≤
      t n ^ 2 * (χ n ^ 2 / (√(κE n u + (z n u).im) + χ n)) := by
    rcases (add_nonneg hs hχ).lt_or_eq with hpos | h0
    · rw [mul_pow, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sq_nonneg _) hpos ?_)
        (sq_nonneg _)
      nlinarith
    · have hχ0 : χ n = 0 := by linarith
      simp [hχ0]
  have h2 : ((n : ℝ) * (z n u).im)⁻¹ ≤ t n ^ 2 * ((n : ℝ) * (z n u).im)⁻¹ :=
    le_mul_of_one_le_left hi (by nlinarith)
  nlinarith

/-- `1/(n²η) ≤ 1/(nη)`. -/
theorem inv_sq_le_inv (n : ℕ) {η : ℝ} (hη : 0 < η) :
    ((n : ℝ) ^ 2 * η)⁻¹ ≤ ((n : ℝ) * η)⁻¹ := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · have hn : (1 : ℝ) ≤ n := by exact_mod_cast h
    apply inv_anti₀ (by positivity)
    exact mul_le_mul_of_nonneg_right (by nlinarith) hη.le

/-- Averaged estimates at scale `PsiAv` with level `3n^ε χ` for every positive ε,
together with norm closeness and boundedness of the approximating matrices and their
empirical transforms, give the original averaged law at scale `PsiAv` with level χ. -/
theorem untrunc_avg_from_cor (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ)
    (Zt : ℝ → ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ) (κE : ∀ n, U n → ℝ) (χ : ℕ → ℝ)
    (hχ : ∀ n, 0 ≤ χ n) {K : ℝ} (hK : 1 ≤ K)
    (hB : ∀ n, (B n)ᵀ = B n) (hA : ∀ n, (A n)ᵀ = A n) (hAK : ∀ n, ‖(A n).map Complex.ofReal‖ ≤ K)
    (hz : ∀ n u, 0 < (z n u).im) (hη : ∀ (n : ℕ) u, (n : ℝ)⁻¹ ≤ (z n u).im)
    (hηK : ∀ n u, (z n u).im ≤ K) (hp : ∀ n : ℕ, (p n : ℝ) ≤ K * n)
    (hclose : ∀ ε : ℝ, 0 < ε →
      WHP μ fun n => {ω | ‖(Z n ω - Zt ε n ω).map Complex.ofReal‖ ≤ (n : ℝ) ^ (-2 : ℝ)})
    (hnorm : ∀ ε : ℝ, 0 < ε → WHP μ fun n => {ω | ‖(Zt ε n ω).map Complex.ofReal‖ ≤ K})
    (hmt : ∀ ε : ℝ, 0 < ε →
      SDom μ (fun n u ω => ‖mn (B n) (A n) (z n u) (Zt ε n ω)‖) (fun _ _ _ => K))
    (hav : ∀ ε : ℝ, 0 < ε →
      SDom μ (fun n u ω => ‖mn (B n) (A n) (z n u) (Zt ε n ω) - mdet (B n) (A n) (z n u)‖)
        (fun n u _ => PsiAv z κE (fun (k : ℕ) => 3 * (k : ℝ) ^ ε * χ k) n u)) :
    SDom μ (fun n u ω => ‖mn (B n) (A n) (z n u) (Z n ω) - mdet (B n) (A n) (z n u)‖)
      (fun n u _ => PsiAv z κE χ n u) := by
  have hP0 : ∀ n u, 0 ≤ PsiAv z κE χ n u := fun n u => by
    unfold PsiAv
    have := hz n u; have := hχ n
    have := Real.sqrt_nonneg (κE n u + (z n u).im)
    positivity
  refine untrunc_transfer_avg (fun n u ω => mn (B n) (A n) (z n u) (Z n ω))
    (fun n u => mdet (B n) (A n) (z n u)) (fun n u => PsiAv z κE χ n u)
    (fun n u => (z n u).im) hP0 (fun n u => ?_) (c := 9) (fun ε hε => ?_)
  · refine (inv_sq_le_inv n (hz n u)).trans ?_
    unfold PsiAv
    have := hz n u; have := hχ n
    have := Real.sqrt_nonneg (κE n u + (z n u).im)
    have : 0 ≤ χ n ^ 2 / (√(κE n u + (z n u).im) + χ n) := by positivity
    linarith
  · refine ⟨fun n u ω => mn (B n) (A n) (z n u) (Zt (ε / 2) n ω), ?_,
      untrunc_avg_sdom Z (Zt (ε / 2)) hK hB hA hAK hz hη hηK hp (hclose _ (by linarith))
        (hnorm _ (by linarith)) (hmt _ (by linarith))⟩
    refine (hav (ε / 2) (by linarith)).mono_right_ev ?_
    filter_upwards [eventually_one_le_natCast] with n hn u ω
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (ε / 2) := Real.one_le_rpow hn (by linarith)
    have hs := PsiAv_scale (z := z) κE χ (fun (k : ℕ) => 3 * (k : ℝ) ^ (ε / 2)) u (hχ n)
      (by show (1 : ℝ) ≤ 3 * (n : ℝ) ^ (ε / 2); linarith) (hz n u).le
    have e : (3 * (n : ℝ) ^ (ε / 2)) ^ 2 = 9 * (n : ℝ) ^ ε := by
      rw [mul_pow, sq ((n : ℝ) ^ (ε / 2)), ← Real.rpow_add' (Nat.cast_nonneg n) (by linarith),
        show ε / 2 + ε / 2 = ε by ring]
      norm_num
    show PsiAv z κE (fun (k : ℕ) => 3 * (k : ℝ) ^ (ε / 2) * χ k) n u ≤
      9 * (n : ℝ) ^ ε * PsiAv z κE χ n u
    refine hs.trans (le_of_eq ?_)
    show (3 * (n : ℝ) ^ (ε / 2)) ^ 2 * PsiAv z κE χ n u = _
    rw [e]

/-- Anisotropic estimates at scale `3n^ε χ + R` for every positive ε and bounded
anisotropic forms of the approximating resolvents give scale χ + R, assuming
norm closeness, boundedness, and `R ≥ 1/(nη)`. -/
theorem untrunc_aniso_from_cor (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ)
    (Zt : ℝ → ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ) (χ : ℕ → ℝ) (R : ∀ n, U n → ℝ)
    (hχ : ∀ n, 0 ≤ χ n) (hR : ∀ (n : ℕ) u, ((n : ℝ) * (z n u).im)⁻¹ ≤ R n u) {K : ℝ} (hK : 1 ≤ K)
    (hB : ∀ n, (B n)ᵀ = B n) (hA : ∀ n, (A n)ᵀ = A n) (hAK : ∀ n, ‖(A n).map Complex.ofReal‖ ≤ K)
    (hz : ∀ n u, 0 < (z n u).im) (hη : ∀ (n : ℕ) u, (n : ℝ)⁻¹ ≤ (z n u).im)
    (hηK : ∀ n u, (z n u).im ≤ K)
    (hclose : ∀ ε : ℝ, 0 < ε →
      WHP μ fun n => {ω | ‖(Z n ω - Zt ε n ω).map Complex.ofReal‖ ≤ (n : ℝ) ^ (-2 : ℝ)})
    (hnorm : ∀ ε : ℝ, 0 < ε → WHP μ fun n => {ω | ‖(Zt ε n ω).map Complex.ofReal‖ ≤ K})
    (hJb : ∀ ε : ℝ, 0 < ε →
      ODomMat μ (fun n u ω => Jmat (B n) (A n) (z n u) (Zt ε n ω)) (fun _ _ _ => K))
    (han : ∀ ε : ℝ, 0 < ε →
      ODomMat μ (fun n u ω => Jmat (B n) (A n) (z n u) (Zt ε n ω) -
          Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u)))
        (fun n u _ => 3 * (n : ℝ) ^ ε * χ n + R n u)) :
    ODomMat μ (fun n u ω => Jmat (B n) (A n) (z n u) (Z n ω) -
        Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u)))
      (fun n u _ => χ n + R n u) := by
  have hR0 : ∀ n u, 0 ≤ R n u := fun n u =>
    (by have := hz n u; positivity : (0 : ℝ) ≤ _).trans (hR n u)
  have h := untrunc_transfer_aniso (μ := μ)
    (fun n u ω => Jmat (B n) (A n) (z n u) (Z n ω))
    (fun n u => Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u)))
    (fun n => 3 * χ n) R (fun n u => (z n u).im) (fun n => by have := hχ n; positivity) hR0
    (fun n u => (inv_sq_le_inv n (hz n u)).trans (hR n u))
    (fun ε hε => ⟨fun n u ω => Jmat (B n) (A n) (z n u) (Zt ε n ω),
      (han ε hε).mono_right fun n v ω => le_of_eq (by ring),
      untrunc_aniso Z (Zt ε) hK hB hA hAK hz hη hηK (hclose ε hε) (hnorm ε hε) (hJb ε hε)⟩)
  unfold ODomMat at h ⊢
  refine SDom.of_const_mul 3 (fun n v ω => by
    have := hχ n; have := hR0 n v.1; positivity) (h.mono_right fun n v ω => ?_)
  have := hχ n; have := hR0 n v.1
  have hxy := mul_nonneg (Real.sqrt_nonneg (∑ a, v.2.1 a ^ 2)) (Real.sqrt_nonneg (∑ a, v.2.2 a ^ 2))
  show (3 * χ n + R n v.1) * (√(∑ a, v.2.1 a ^ 2) * √(∑ a, v.2.2 a ^ 2)) ≤
    3 * ((χ n + R n v.1) * (√(∑ a, v.2.1 a ^ 2) * √(∑ a, v.2.2 a ^ 2)))
  nlinarith

variable {φ : ∀ n, U n → ℝ} {K : ℝ}

/-- Models approximating Z at every positive level, with the stated norm closeness
and averaged and anisotropic laws, give averaged scale `PsiAv` and the displayed
anisotropic scale involving X under `Im m ≤ C X`. -/
theorem Model.untrunc_edge (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ)
    (Zt : ℝ → ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ)
    (Ht : ∀ ε : ℝ, 0 < ε → Model μ p B A (Zt ε) z φ K) {χ : ℕ → ℝ} (hχ : ∀ n, 0 ≤ χ n)
    (κ κE X : ∀ n, U n → ℝ) {C : ℝ} (hC : 0 ≤ C) (hκE : ∀ n u, κE n u ≤ κ n u)
    (hmX : ∀ n u, (mdet (B n) (A n) (z n u)).im ≤ C * X n u)
    (hΛt : ∀ ε : ℝ, 0 < ε →
      SDom μ (fun n u ω => ‖mn (B n) (A n) (z n u) (Zt ε n ω) - mdet (B n) (A n) (z n u)‖)
        (fun n u _ => (3 * (n : ℝ) ^ ε * χ n) ^ 2 / (√(κ n u + (z n u).im) +
          3 * (n : ℝ) ^ ε * χ n) + ((n : ℝ) * (z n u).im)⁻¹))
    (hJt : ∀ ε : ℝ, 0 < ε →
      ODomMat μ (fun n u ω => Jmat (B n) (A n) (z n u) (Zt ε n ω) -
          Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u)))
        (fun n u _ => 3 * (n : ℝ) ^ ε * χ n +
          PsiT z (fun n u => (mdet (B n) (A n) (z n u)).im) n u))
    (hη : ∀ (n : ℕ) u, (n : ℝ)⁻¹ ≤ (z n u).im) (hηK : ∀ n u, (z n u).im ≤ K)
    (hp : ∀ n : ℕ, (p n : ℝ) ≤ K * n)
    (hclose : ∀ ε : ℝ, 0 < ε →
      WHP μ fun n => {ω | ‖(Z n ω - Zt ε n ω).map Complex.ofReal‖ ≤ (n : ℝ) ^ (-2 : ℝ)})
    (hnorm : ∀ ε : ℝ, 0 < ε → WHP μ fun n => {ω | ‖(Zt ε n ω).map Complex.ofReal‖ ≤ K})
    (hmt : ∀ ε : ℝ, 0 < ε →
      SDom μ (fun n u ω => ‖mn (B n) (A n) (z n u) (Zt ε n ω)‖) (fun _ _ _ => K))
    (hJb : ∀ ε : ℝ, 0 < ε →
      ODomMat μ (fun n u ω => Jmat (B n) (A n) (z n u) (Zt ε n ω)) (fun _ _ _ => K))
    :
    SDom μ (fun n u ω => ‖mn (B n) (A n) (z n u) (Z n ω) - mdet (B n) (A n) (z n u)‖)
        (fun n u _ => PsiAv z κE χ n u) ∧
      ODomMat μ (fun n u ω => Jmat (B n) (A n) (z n u) (Z n ω) -
          Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u)))
        (fun n u _ => χ n + (√C * √(X n u / ((n : ℝ) * (z n u).im)) +
          ((n : ℝ) * (z n u).im)⁻¹)) := by
  have H1 := Ht 1 one_pos
  have hχe : ∀ ε : ℝ, 0 < ε → ∀ n : ℕ, 0 ≤ 3 * (n : ℝ) ^ ε * χ n := fun ε _ n => by
    have := hχ n; have := Real.rpow_nonneg (Nat.cast_nonneg n) ε; positivity
  have hc := fun ε (hε : 0 < ε) => (Ht ε hε).cor_truncated_edge
    (χ := fun (k : ℕ) => 3 * (k : ℝ) ^ ε * χ k)
    κ κE X hC (hχe ε hε) hκE hmX (hΛt ε hε) (hJt ε hε)
  refine ⟨untrunc_avg_from_cor Z Zt κE χ hχ H1.one_le H1.symm_B H1.symm_A H1.norm_A H1.im_z hη
    hηK hp hclose hnorm hmt (fun ε hε => (hc ε hε).1), ?_⟩
  refine untrunc_aniso_from_cor Z Zt χ (fun n u => √C * √(X n u / ((n : ℝ) * (z n u).im)) +
    ((n : ℝ) * (z n u).im)⁻¹) hχ (fun n u => ?_) H1.one_le H1.symm_B H1.symm_A H1.norm_A H1.im_z
    hη hηK hclose hnorm hJb (fun ε hε => (hc ε hε).2)
  have := mul_nonneg (Real.sqrt_nonneg C) (Real.sqrt_nonneg (X n u / ((n : ℝ) * (z n u).im)))
  linarith

end Apply

end AnisotropicLocalLaws
