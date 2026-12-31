import AnisotropicLocalLaws.Comparison.DerivativeAlgebra
import AnisotropicLocalLaws.LocalLaw.EdgeAndBulk

/-! # Expectation identities for covariance corrections

`remTwo` defines the second-cumulant remainder for an entry times a resolvent entry.
`expect_XJ_row2` separates diagonal and off-diagonal covariance contributions.
`expect_Ups_row2` and `expect_Ups_row1` identify the expected fluctuation
with the off-diagonal correction and the corresponding row remainder.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u v

namespace AnisotropicLocalLaws

/-! ### Entries of the products -/

section Alg
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]

/-- `(M D_{μ i} N)_{ab} = M_{aμ} N_{ib} + M_{ai} N_{μb}`. -/
theorem entry_D (M N : Matrix (Idx p n) (Idx p n) ℂ) (a b : Idx p n) (m : n) (i : p) :
    (M * Dmat m i * N) a b =
      M a (lab2 m) * N (lab1 i) b + M a (lab1 i) * N (lab2 m) b := by
  have h := form_D M N (Pi.single a 1) (Pi.single b 1) m i
  have e1 : ∀ (G : Matrix (Idx p n) (Idx p n) ℂ) (c : Idx p n),
      (G *ᵥ Pi.single b 1) c = G c b := fun G c => congrFun (Matrix.mulVec_single_one G b) c
  have e2 : ∀ (G : Matrix (Idx p n) (Idx p n) ℂ) (c : Idx p n),
      (Pi.single a 1 ᵥ* G) c = G a c := fun G c => congrFun (Matrix.single_one_vecMul a G) c
  simpa only [single_one_dotProduct, e1, e2] using h

omit [DecidableEq p] in
/-- `(M P₂ N)_{ac} = ∑_{μ ∈ I₂} M_{aμ} N_{μc}`. -/
theorem mul_P2_mul_apply (M N : Matrix (Idx p n) (Idx p n) ℂ) (a c : Idx p n) :
    (M * P2 * N : Matrix (Idx p n) (Idx p n) ℂ) a c = ∑ m : n, M a (lab2 m) * N (lab2 m) c := by
  simp [Matrix.mul_apply, P2, Fintype.sum_sum_type, Matrix.one_apply]

omit [DecidableEq p] [DecidableEq n] in
/-- `(X K)_{μ b} = ∑_{i ∈ I₁} z_{μ i} K_{i b}` for `μ ∈ I₂`. -/
theorem Xmat_mul_row2 (Z : Matrix n p ℝ) (K : Matrix (Idx p n) (Idx p n) ℂ) (m : n)
    (b : Idx p n) : (Xmat Z * K) (lab2 m) b = ∑ i : p, (Z m i : ℂ) * K (lab1 i) b := by
  show (Xmat Z * K) (Sum.inr (Sum.inl m)) b = ∑ i : p, (Z m i : ℂ) * K (Sum.inl i) b
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [Xmat, realNoiseMatrix]

omit [DecidableEq p] [DecidableEq n] in
/-- `(X K)_{i b} = ∑_{μ ∈ I₂} z_{μ i} K_{μ b}` for `i ∈ I₁`. -/
theorem Xmat_mul_row1 (Z : Matrix n p ℝ) (K : Matrix (Idx p n) (Idx p n) ℂ) (i : p)
    (b : Idx p n) : (Xmat Z * K) (lab1 i) b = ∑ m : n, (Z m i : ℂ) * K (lab2 m) b := by
  show (Xmat Z * K) (Sum.inl i) b = ∑ m : n, (Z m i : ℂ) * K (Sum.inr (Sum.inl m)) b
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [Xmat, realNoiseMatrix]

/-- The rows of `diag(a I_p, b I_n, 0) N` with a label in `I₂`. -/
theorem diag3_mul_row2 (a b : ℂ) (N : Matrix (Idx p n) (Idx p n) ℂ) (m : n) (c : Idx p n) :
    (diag3 a b * N : Matrix (Idx p n) (Idx p n) ℂ) (lab2 m) c = b * N (lab2 m) c := by
  show (diag3 a b * N : Matrix (Idx p n) (Idx p n) ℂ) (Sum.inr (Sum.inl m)) c =
    b * N (Sum.inr (Sum.inl m)) c
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [diag3, Matrix.one_apply]

/-- The rows of `diag(a I_p, b I_n, 0) N` with a label in `I₁`. -/
theorem diag3_mul_row1 (a b : ℂ) (N : Matrix (Idx p n) (Idx p n) ℂ) (i : p) (c : Idx p n) :
    (diag3 a b * N : Matrix (Idx p n) (Idx p n) ℂ) (lab1 i) c = a * N (lab1 i) c := by
  show (diag3 a b * N : Matrix (Idx p n) (Idx p n) ℂ) (Sum.inl i) c = a * N (Sum.inl i) c
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [diag3, Matrix.one_apply]

/-- `(Γ_d[K] N)_{μ b} = n⁻¹ ∑_{i ∈ I₁} K_{ii} N_{μ b}` for `μ ∈ I₂`. -/
theorem Gamd_mul_row2 (K N : Matrix (Idx p n) (Idx p n) ℂ) (m : n) (b : Idx p n) :
    (Gamd K * N) (lab2 m) b = ninv n * ∑ i : p, K (lab1 i) (lab1 i) * N (lab2 m) b := by
  rw [Gamd_eq_diag3, diag3_mul_row2, mul_assoc]
  exact congrArg (fun x => ninv n * x)
    (Finset.sum_mul Finset.univ (fun i : p => K (lab1 i) (lab1 i)) (N (lab2 m) b))

/-- `(Γ_d[K] N)_{i b} = n⁻¹ ∑_{μ ∈ I₂} K_{μμ} N_{i b}` for `i ∈ I₁`. -/
theorem Gamd_mul_row1 (K N : Matrix (Idx p n) (Idx p n) ℂ) (i : p) (b : Idx p n) :
    (Gamd K * N) (lab1 i) b = ninv n * ∑ m : n, K (lab2 m) (lab2 m) * N (lab1 i) b := by
  rw [Gamd_eq_diag3, diag3_mul_row1, mul_assoc]
  exact congrArg (fun x => ninv n * x)
    (Finset.sum_mul Finset.univ (fun m : n => K (lab2 m) (lab2 m)) (N (lab1 i) b))

omit [DecidableEq p] [DecidableEq n] in
/-- `(Γ_o[K] N)_{μ b} = n⁻¹ ∑_{i ∈ I₁} K_{iμ} N_{i b}` for `μ ∈ I₂`. -/
theorem Gamo_mul_row2 (K N : Matrix (Idx p n) (Idx p n) ℂ) (m : n) (b : Idx p n) :
    (Gamo K * N) (lab2 m) b = ninv n * ∑ i : p, K (lab1 i) (lab2 m) * N (lab1 i) b := by
  show (Gamo K * N) (Sum.inr (Sum.inl m)) b =
    ninv n * ∑ i : p, K (Sum.inl i) (Sum.inr (Sum.inl m)) * N (Sum.inl i) b
  rw [Gamo, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [transposeChannels]

omit [DecidableEq p] [DecidableEq n] in
/-- `(Γ_o[K] N)_{i b} = n⁻¹ ∑_{μ ∈ I₂} K_{μi} N_{μ b}` for `i ∈ I₁`. -/
theorem Gamo_mul_row1 (K N : Matrix (Idx p n) (Idx p n) ℂ) (i : p) (b : Idx p n) :
    (Gamo K * N) (lab1 i) b = ninv n * ∑ m : n, K (lab2 m) (lab1 i) * N (lab2 m) b := by
  show (Gamo K * N) (Sum.inl i) b =
    ninv n * ∑ m : n, K (Sum.inr (Sum.inl m)) (Sum.inl i) * N (Sum.inr (Sum.inl m)) b
  rw [Gamo, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [transposeChannels]

variable {B : Matrix p p ℝ} {A : Matrix n n ℝ} {z : ℂ}

/-- `J_{ab} = J_{ba}`. -/
theorem J_entry_symm (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ)
    (a b : Idx p n) : Jmat B A z Z a b = Jmat B A z Z b a :=
  congrFun (congrFun (J_symm hB hA hz Z) b) a

/-- For a second-block row, `(Γ_o[J] J)_{μb} = n⁻¹ (J P₁ J)_{μb}`
when the deterministic matrices are real symmetric and the height is positive. -/
theorem Gamo_J_row2 (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) (m : n)
    (b : Idx p n) :
    (Gamo (Jmat B A z Z) * Jmat B A z Z) (lab2 m) b =
      ninv n * (Jmat B A z Z * P1 * Jmat B A z Z : Matrix (Idx p n) (Idx p n) ℂ) (lab2 m) b := by
  rw [Gamo_mul_row2, mul_P1_mul_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [J_entry_symm hB hA hz Z (lab1 i) (lab2 m)]

/-- For `i ∈ I₁`: `(Γ_o[J]J)_{ib} = n⁻¹ (J P₂ J)_{ib}`. -/
theorem Gamo_J_row1 (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) (i : p)
    (b : Idx p n) :
    (Gamo (Jmat B A z Z) * Jmat B A z Z) (lab1 i) b =
      ninv n * (Jmat B A z Z * P2 * Jmat B A z Z : Matrix (Idx p n) (Idx p n) ℂ) (lab1 i) b := by
  rw [Gamo_mul_row1, mul_P2_mul_apply]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [J_entry_symm hB hA hz Z (lab2 m) (lab1 i)]

/-- At every replacement value, the derivative of a resolvent entry is
`-(J_{aμ} J_{ib} + J_{ai} J_{μb})`. -/
theorem J_entry_hasDerivAt (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ)
    (m : n) (i : p) (a b : Idx p n) (h : ℝ) :
    HasDerivAt (fun t : ℝ => Jmat B A z (replaceRealEntry Z m i t) a b)
      (-(Jmat B A z (replaceRealEntry Z m i h) a (lab2 m) *
          Jmat B A z (replaceRealEntry Z m i h) (lab1 i) b +
        Jmat B A z (replaceRealEntry Z m i h) a (lab1 i) *
          Jmat B A z (replaceRealEntry Z m i h) (lab2 m) b)) h := by
  have h1 := (matrixBilinearCLM (Pi.single a 1) (Pi.single b 1)).hasFDerivAt.comp_hasDerivAt h
    (J_hasDerivAt hB hA hz Z m i h)
  have e : ∀ G : Matrix (Idx p n) (Idx p n) ℂ,
      matrixBilinearCLM (Pi.single a 1) (Pi.single b 1) G = G a b := fun G => by
    rw [matrixBilinearCLM_apply]
    exact (single_one_dotProduct a _).trans (congrFun (Matrix.mulVec_single_one G b) a)
  have h2 : HasDerivAt (fun t : ℝ => Jmat B A z (replaceRealEntry Z m i t) a b)
      ((-Jmat B A z (replaceRealEntry Z m i h) * Dmat m i *
        Jmat B A z (replaceRealEntry Z m i h)) a b) h := by
    simpa only [Function.comp_def, e] using h1
  rw [neg_mul, neg_mul, Matrix.neg_apply, entry_D] at h2
  exact h2

/-- At the current entry value, the resolvent-entry derivative is
`-(J_{aμ} J_{ib} + J_{ai} J_{μb})`. -/
theorem J_entry_deriv (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ)
    (m : n) (i : p) (a b : Idx p n) :
    deriv (fun t : ℝ => Jmat B A z (replaceRealEntry Z m i t) a b) (Z m i) =
      -(Jmat B A z Z a (lab2 m) * Jmat B A z Z (lab1 i) b +
        Jmat B A z Z a (lab1 i) * Jmat B A z Z (lab2 m) b) := by
  have h := (J_entry_hasDerivAt hB hA hz Z m i a b (Z m i)).deriv
  rwa [replaceRealEntry_original] at h

end Alg

/-! ### Integrability -/

section Meas
variable {p n : Type*} [Fintype p] [Fintype n] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A continuous function of a matrix with measurable entries bounded by `χ` is integrable. -/
theorem integrable_of_entry_bound [IsFiniteMeasure P] {Z : Ω → Matrix n p ℝ}
    (hZ : ∀ a b, Measurable fun ω => Z ω a b) {χ : ℝ} (hb : ∀ ω a b, |Z ω a b| ≤ χ)
    {G : Matrix n p ℝ → ℂ} (hG : Continuous G) : Integrable (fun ω => G (Z ω)) P := by
  have hc : Continuous fun r : n × p → ℝ => G (matOf r) := hG.comp matOf_continuous
  have hK : IsCompact (Set.pi Set.univ fun _ : n × p => Set.Icc (-χ) χ) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  have h2 : Measurable fun ω => fun s : n × p => Z ω s.1 s.2 :=
    measurable_pi_iff.mpr fun s => hZ s.1 s.2
  have hm : Measurable fun ω => G (Z ω) := hc.measurable.comp h2
  exact Integrable.of_bound hm.aestronglyMeasurable C
    (Eventually.of_forall fun ω => hC (fun s => Z ω s.1 s.2) fun s _ => abs_le.mp (hb ω s.1 s.2))

end Meas

/-! ### The remainder and the identities for one matrix size -/

section One
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {Ω : Type*} [MeasurableSpace Ω]

section Defs
variable (P : Measure Ω) (B : Matrix p p ℝ) (A : Matrix n n ℝ) (z : ℂ) (Z : Ω → Matrix n p ℝ)

/-- The remainder `E[z_{μi} J_{ab}] - κ₂(z_{μi}) E[∂_{μi} J_{ab}]`,
with the derivative evaluated at the current entry value. -/
noncomputable def remTwo (m : n) (i : p) (a b : Idx p n) : ℂ :=
  (∫ ω, (Z ω m i : ℂ) * Jmat B A z (Z ω) a b ∂P) -
    ((CumulantRecursion.cumulant 2 (fun ω => Z ω m i) P : ℝ) : ℂ) *
      ∫ ω, deriv (fun t : ℝ => Jmat B A z (replaceRealEntry (Z ω) m i t) a b) (Z ω m i) ∂P

/-- The sum over first-block indices of the second-cumulant remainders
for the terms `z_{μi} J_{ib}`. -/
noncomputable def remRow2 (m : n) (b : Idx p n) : ℂ :=
  ∑ i : p, remTwo P B A z Z m i (lab1 i) b

/-- The sum over second-block indices of the second-cumulant remainders
for the terms `z_{μi} J_{μb}`. -/
noncomputable def remRow1 (i : p) (b : Idx p n) : ℂ :=
  ∑ m : n, remTwo P B A z Z m i (lab2 m) b

end Defs

variable {P : Measure Ω} {B : Matrix p p ℝ} {A : Matrix n n ℝ} {z : ℂ} {Z : Ω → Matrix n p ℝ}

/-- Products of two entries of `J` are integrable. -/
theorem integrable_JJ [IsFiniteMeasure P] (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im)
    (hZ : ∀ a b, Measurable fun ω => Z ω a b) {χ : ℝ} (hb : ∀ ω a b, |Z ω a b| ≤ χ)
    (a b c d : Idx p n) :
    Integrable (fun ω => Jmat B A z (Z ω) a b * Jmat B A z (Z ω) c d) P := by
  have hJ : Continuous fun M : Matrix n p ℝ => Jmat B A z M :=
    (J_contDiff_matrix hB hA hz).continuous
  exact integrable_of_entry_bound hZ hb ((hJ.matrix_elem a b).mul (hJ.matrix_elem c d))

/-- An entry of `Z` times an entry of `J` is integrable. -/
theorem integrable_ZJ [IsFiniteMeasure P] (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im)
    (hZ : ∀ a b, Measurable fun ω => Z ω a b) {χ : ℝ} (hb : ∀ ω a b, |Z ω a b| ≤ χ)
    (m : n) (i : p) (a b : Idx p n) :
    Integrable (fun ω => (Z ω m i : ℂ) * Jmat B A z (Z ω) a b) P := by
  have hJ : Continuous fun M : Matrix n p ℝ => Jmat B A z M :=
    (J_contDiff_matrix hB hA hz).continuous
  have h1 : Continuous fun M : Matrix n p ℝ => (M m i : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_id.matrix_elem m i)
  exact integrable_of_entry_bound hZ hb (h1.mul (hJ.matrix_elem a b))

/-- The expectation `E[z_{μi} J_{ab}]` equals the negative second cumulant
times the sum of the two resolvent-product expectations, plus `remTwo`. -/
theorem remTwo_expansion [IsFiniteMeasure P] (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im)
    (hZ : ∀ a b, Measurable fun ω => Z ω a b) {χ : ℝ} (hb : ∀ ω a b, |Z ω a b| ≤ χ)
    (m : n) (i : p) (a b : Idx p n) :
    ∫ ω, (Z ω m i : ℂ) * Jmat B A z (Z ω) a b ∂P =
      -(((CumulantRecursion.cumulant 2 (fun ω => Z ω m i) P : ℝ) : ℂ) *
        ((∫ ω, Jmat B A z (Z ω) a (lab2 m) * Jmat B A z (Z ω) (lab1 i) b ∂P) +
          ∫ ω, Jmat B A z (Z ω) a (lab1 i) * Jmat B A z (Z ω) (lab2 m) b ∂P)) +
        remTwo P B A z Z m i a b := by
  have h1 := integrable_JJ (P := P) hB hA hz hZ hb a (lab2 m) (lab1 i) b
  have h2 := integrable_JJ (P := P) hB hA hz hZ hb a (lab1 i) (lab2 m) b
  unfold remTwo
  simp only [J_entry_deriv hB hA hz]
  rw [integral_neg, integral_add h1 h2]
  ring

/-- For a second-block row and normalized second cumulants, `E(XJ)_{μb}`
is the negative normalized sum of the two resolvent-product expectations
plus the row remainder. -/
theorem expect_XJ_row2_sum [IsFiniteMeasure P] (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im)
    (hZ : ∀ a b, Measurable fun ω => Z ω a b) {χ : ℝ} (hb : ∀ ω a b, |Z ω a b| ≤ χ)
    (hκ : ∀ m i, CumulantRecursion.cumulant 2 (fun ω => Z ω m i) P = (Fintype.card n : ℝ)⁻¹)
    (m : n) (b : Idx p n) :
    ∫ ω, (Xmat (Z ω) * Jmat B A z (Z ω)) (lab2 m) b ∂P =
      -(ninv n * ∑ i : p, ∫ ω, Jmat B A z (Z ω) (lab1 i) (lab1 i) *
          Jmat B A z (Z ω) (lab2 m) b ∂P) -
        ninv n * ∑ i : p, ∫ ω, Jmat B A z (Z ω) (lab1 i) (lab2 m) *
          Jmat B A z (Z ω) (lab1 i) b ∂P +
        remRow2 P B A z Z m b := by
  simp only [Xmat_mul_row2]
  rw [integral_finsetSum _ fun i _ => integrable_ZJ hB hA hz hZ hb m i (lab1 i) b]
  simp only [remTwo_expansion hB hA hz hZ hb, hκ]
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    remRow2, ninv]
  push_cast
  ring

/-- The integral of `(Γ_d[J]J)_{μb}`, `μ ∈ I₂`. -/
theorem integral_Gamd_row2 [IsFiniteMeasure P] (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im)
    (hZ : ∀ a b, Measurable fun ω => Z ω a b) {χ : ℝ} (hb : ∀ ω a b, |Z ω a b| ≤ χ)
    (m : n) (b : Idx p n) :
    Integrable (fun ω => (Gamd (Jmat B A z (Z ω)) * Jmat B A z (Z ω)) (lab2 m) b) P ∧
      ∫ ω, (Gamd (Jmat B A z (Z ω)) * Jmat B A z (Z ω)) (lab2 m) b ∂P =
        ninv n * ∑ i : p, ∫ ω, Jmat B A z (Z ω) (lab1 i) (lab1 i) *
          Jmat B A z (Z ω) (lab2 m) b ∂P := by
  have hI := fun i : p => integrable_JJ (P := P) hB hA hz hZ hb (lab1 i) (lab1 i) (lab2 m) b
  simp only [Gamd_mul_row2]
  refine ⟨(integrable_finsetSum _ fun i _ => hI i).const_mul _, ?_⟩
  rw [integral_const_mul, integral_finsetSum _ fun i _ => hI i]

/-- The integral of `(Γ_o[J]J)_{μb}`, `μ ∈ I₂`. -/
theorem integral_Gamo_row2 [IsFiniteMeasure P] (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im)
    (hZ : ∀ a b, Measurable fun ω => Z ω a b) {χ : ℝ} (hb : ∀ ω a b, |Z ω a b| ≤ χ)
    (m : n) (b : Idx p n) :
    ∫ ω, (Gamo (Jmat B A z (Z ω)) * Jmat B A z (Z ω)) (lab2 m) b ∂P =
      ninv n * ∑ i : p, ∫ ω, Jmat B A z (Z ω) (lab1 i) (lab2 m) *
        Jmat B A z (Z ω) (lab1 i) b ∂P := by
  have hI := fun i : p => integrable_JJ (P := P) hB hA hz hZ hb (lab1 i) (lab2 m) (lab1 i) b
  simp only [Gamo_mul_row2]
  rw [integral_const_mul, integral_finsetSum _ fun i _ => hI i]

/-- For a second-block row and normalized second cumulants, the expectation
of `XJ` is the negative sum of its diagonal and off-diagonal covariance
contributions, plus the row remainder. -/
theorem expect_XJ_row2 [IsFiniteMeasure P] (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im)
    (hZ : ∀ a b, Measurable fun ω => Z ω a b) {χ : ℝ} (hb : ∀ ω a b, |Z ω a b| ≤ χ)
    (hκ : ∀ m i, CumulantRecursion.cumulant 2 (fun ω => Z ω m i) P = (Fintype.card n : ℝ)⁻¹)
    (m : n) (b : Idx p n) :
    ∫ ω, (Xmat (Z ω) * Jmat B A z (Z ω)) (lab2 m) b ∂P =
      -(∫ ω, (Gamd (Jmat B A z (Z ω)) * Jmat B A z (Z ω)) (lab2 m) b ∂P) -
        (∫ ω, (Gamo (Jmat B A z (Z ω)) * Jmat B A z (Z ω)) (lab2 m) b ∂P) +
        remRow2 P B A z Z m b := by
  rw [(integral_Gamd_row2 hB hA hz hZ hb m b).2, integral_Gamo_row2 hB hA hz hZ hb m b]
  exact expect_XJ_row2_sum hB hA hz hZ hb hκ m b

/-- `(XJ)_{μb}` is integrable, `μ ∈ I₂`. -/
theorem integrable_XJ_row2 [IsFiniteMeasure P] (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im)
    (hZ : ∀ a b, Measurable fun ω => Z ω a b) {χ : ℝ} (hb : ∀ ω a b, |Z ω a b| ≤ χ)
    (m : n) (b : Idx p n) :
    Integrable (fun ω => (Xmat (Z ω) * Jmat B A z (Z ω)) (lab2 m) b) P := by
  simp only [Xmat_mul_row2]
  exact integrable_finsetSum _ fun i _ => integrable_ZJ hB hA hz hZ hb m i (lab1 i) b

/-- For a second-block row and normalized second cumulants,
`E Υ_{μb} = -E(Γ_o[J] J)_{μb} + remRow2`. -/
theorem expect_Ups_row2 [IsFiniteMeasure P] (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im)
    (hZ : ∀ a b, Measurable fun ω => Z ω a b) {χ : ℝ} (hb : ∀ ω a b, |Z ω a b| ≤ χ)
    (hκ : ∀ m i, CumulantRecursion.cumulant 2 (fun ω => Z ω m i) P = (Fintype.card n : ℝ)⁻¹)
    (m : n) (b : Idx p n) :
    ∫ ω, Ups B A z (Z ω) (lab2 m) b ∂P =
      -(∫ ω, (Gamo (Jmat B A z (Z ω)) * Jmat B A z (Z ω)) (lab2 m) b ∂P) +
        remRow2 P B A z Z m b := by
  have e : ∀ ω, Ups B A z (Z ω) (lab2 m) b =
      (Xmat (Z ω) * Jmat B A z (Z ω)) (lab2 m) b +
        (Gamd (Jmat B A z (Z ω)) * Jmat B A z (Z ω)) (lab2 m) b := fun _ => rfl
  simp only [e]
  rw [integral_add (integrable_XJ_row2 hB hA hz hZ hb m b)
    (integral_Gamd_row2 hB hA hz hZ hb m b).1, expect_XJ_row2 hB hA hz hZ hb hκ m b]
  ring

/-! ### The same computation for `i ∈ I₁` -/

/-- For `i ∈ I₁`:
`E (XJ)_{ib} = -n⁻¹ ∑_μ E J_{μμ} J_{ib} - n⁻¹ ∑_μ E J_{μi} J_{μb} + ℛ^{(2)}_{ib}`. -/
theorem expect_XJ_row1_sum [IsFiniteMeasure P] (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im)
    (hZ : ∀ a b, Measurable fun ω => Z ω a b) {χ : ℝ} (hb : ∀ ω a b, |Z ω a b| ≤ χ)
    (hκ : ∀ m i, CumulantRecursion.cumulant 2 (fun ω => Z ω m i) P = (Fintype.card n : ℝ)⁻¹)
    (i : p) (b : Idx p n) :
    ∫ ω, (Xmat (Z ω) * Jmat B A z (Z ω)) (lab1 i) b ∂P =
      -(ninv n * ∑ m : n, ∫ ω, Jmat B A z (Z ω) (lab2 m) (lab2 m) *
          Jmat B A z (Z ω) (lab1 i) b ∂P) -
        ninv n * ∑ m : n, ∫ ω, Jmat B A z (Z ω) (lab2 m) (lab1 i) *
          Jmat B A z (Z ω) (lab2 m) b ∂P +
        remRow1 P B A z Z i b := by
  simp only [Xmat_mul_row1]
  rw [integral_finsetSum _ fun m _ => integrable_ZJ hB hA hz hZ hb m i (lab2 m) b]
  simp only [remTwo_expansion hB hA hz hZ hb, hκ]
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    remRow1, ninv]
  push_cast
  ring

/-- The integral of `(Γ_d[J]J)_{ib}`, `i ∈ I₁`. -/
theorem integral_Gamd_row1 [IsFiniteMeasure P] (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im)
    (hZ : ∀ a b, Measurable fun ω => Z ω a b) {χ : ℝ} (hb : ∀ ω a b, |Z ω a b| ≤ χ)
    (i : p) (b : Idx p n) :
    Integrable (fun ω => (Gamd (Jmat B A z (Z ω)) * Jmat B A z (Z ω)) (lab1 i) b) P ∧
      ∫ ω, (Gamd (Jmat B A z (Z ω)) * Jmat B A z (Z ω)) (lab1 i) b ∂P =
        ninv n * ∑ m : n, ∫ ω, Jmat B A z (Z ω) (lab2 m) (lab2 m) *
          Jmat B A z (Z ω) (lab1 i) b ∂P := by
  have hI := fun m : n => integrable_JJ (P := P) hB hA hz hZ hb (lab2 m) (lab2 m) (lab1 i) b
  simp only [Gamd_mul_row1]
  refine ⟨(integrable_finsetSum _ fun m _ => hI m).const_mul _, ?_⟩
  rw [integral_const_mul, integral_finsetSum _ fun m _ => hI m]

/-- The integral of `(Γ_o[J]J)_{ib}`, `i ∈ I₁`. -/
theorem integral_Gamo_row1 [IsFiniteMeasure P] (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im)
    (hZ : ∀ a b, Measurable fun ω => Z ω a b) {χ : ℝ} (hb : ∀ ω a b, |Z ω a b| ≤ χ)
    (i : p) (b : Idx p n) :
    ∫ ω, (Gamo (Jmat B A z (Z ω)) * Jmat B A z (Z ω)) (lab1 i) b ∂P =
      ninv n * ∑ m : n, ∫ ω, Jmat B A z (Z ω) (lab2 m) (lab1 i) *
        Jmat B A z (Z ω) (lab2 m) b ∂P := by
  have hI := fun m : n => integrable_JJ (P := P) hB hA hz hZ hb (lab2 m) (lab1 i) (lab2 m) b
  simp only [Gamo_mul_row1]
  rw [integral_const_mul, integral_finsetSum _ fun m _ => hI m]

/-- `(XJ)_{ib}` is integrable, `i ∈ I₁`. -/
theorem integrable_XJ_row1 [IsFiniteMeasure P] (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im)
    (hZ : ∀ a b, Measurable fun ω => Z ω a b) {χ : ℝ} (hb : ∀ ω a b, |Z ω a b| ≤ χ)
    (i : p) (b : Idx p n) :
    Integrable (fun ω => (Xmat (Z ω) * Jmat B A z (Z ω)) (lab1 i) b) P := by
  simp only [Xmat_mul_row1]
  exact integrable_finsetSum _ fun m _ => integrable_ZJ hB hA hz hZ hb m i (lab2 m) b

/-- For `i ∈ I₁`: `E Υ_{ib} = -E (Γ_o[J]J)_{ib} + ℛ^{(2)}_{ib}`. -/
theorem expect_Ups_row1_Gamo [IsFiniteMeasure P] (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im)
    (hZ : ∀ a b, Measurable fun ω => Z ω a b) {χ : ℝ} (hb : ∀ ω a b, |Z ω a b| ≤ χ)
    (hκ : ∀ m i, CumulantRecursion.cumulant 2 (fun ω => Z ω m i) P = (Fintype.card n : ℝ)⁻¹)
    (i : p) (b : Idx p n) :
    ∫ ω, Ups B A z (Z ω) (lab1 i) b ∂P =
      -(∫ ω, (Gamo (Jmat B A z (Z ω)) * Jmat B A z (Z ω)) (lab1 i) b ∂P) +
        remRow1 P B A z Z i b := by
  have e : ∀ ω, Ups B A z (Z ω) (lab1 i) b =
      (Xmat (Z ω) * Jmat B A z (Z ω)) (lab1 i) b +
        (Gamd (Jmat B A z (Z ω)) * Jmat B A z (Z ω)) (lab1 i) b := fun _ => rfl
  simp only [e]
  rw [integral_add (integrable_XJ_row1 hB hA hz hZ hb i b)
    (integral_Gamd_row1 hB hA hz hZ hb i b).1, expect_XJ_row1_sum hB hA hz hZ hb hκ i b,
    (integral_Gamd_row1 hB hA hz hZ hb i b).2, integral_Gamo_row1 hB hA hz hZ hb i b]
  ring

/-- For a first-block row and normalized second cumulants,
`E Υ_{ib} = -n⁻¹ E(J P₂ J)_{ib} + remRow1`. -/
theorem expect_Ups_row1 [IsFiniteMeasure P] (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im)
    (hZ : ∀ a b, Measurable fun ω => Z ω a b) {χ : ℝ} (hb : ∀ ω a b, |Z ω a b| ≤ χ)
    (hκ : ∀ m i, CumulantRecursion.cumulant 2 (fun ω => Z ω m i) P = (Fintype.card n : ℝ)⁻¹)
    (i : p) (b : Idx p n) :
    ∫ ω, Ups B A z (Z ω) (lab1 i) b ∂P =
      -(ninv n * ∫ ω, (Jmat B A z (Z ω) * P2 * Jmat B A z (Z ω) :
          Matrix (Idx p n) (Idx p n) ℂ) (lab1 i) b ∂P) +
        remRow1 P B A z Z i b := by
  rw [expect_Ups_row1_Gamo hB hA hz hZ hb hκ i b]
  simp only [Gamo_J_row1 hB hA hz]
  rw [integral_const_mul]

end One

/-! ### The identities for the sequence of models -/

section ModelSection
variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ} {A : ∀ n, Matrix (Fin n) (Fin n) ℝ}
  {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ} {χ : ℕ → ℝ} {τ₀ C4 cχ : ℝ}
  {Ω' : ℕ → Type v} [∀ n, MeasurableSpace (Ω' n)] {μ' : ∀ n, Measure (Ω' n)}
  [∀ n, IsProbabilityMeasure (μ' n)]
  {Zt : ∀ n, Ω' n → Matrix (Fin n) (Fin (p n)) ℝ} {χt : ℕ → ℝ} {C4t ct : ℝ}

/-- `κ₂(z_{μ i}) = n⁻¹` under the truncation assumption. -/
theorem Entries.cumulant_two (E : Entries μ' p Zt χt C4t ct) (n : ℕ) (m : Fin n)
    (i : Fin (p n)) :
    CumulantRecursion.cumulant 2 (fun ω => Zt n ω m i) (μ' n) = (Fintype.card (Fin n) : ℝ)⁻¹ := by
  rw [Fintype.card_fin]
  exact E.kp_one n (m, i)

/-- For a model sequence with truncated entries, the second-block expectation
of `XJ` has both the explicit resolvent-product sum and the covariance-map
form, with the same row remainder. -/
theorem gamma_o_XJ (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (E : Entries μ' p Zt χt C4t ct)
    (n : ℕ) {z : ℂ} (hz : 0 < z.im) (m : Fin n) (b : Ix p n) :
    (∫ ω, (Xmat (Zt n ω) * Jmat (B n) (A n) z (Zt n ω)) (lab2 m) b ∂(μ' n) =
      -(ninv (Fin n) * ∑ i : Fin (p n), ∫ ω, Jmat (B n) (A n) z (Zt n ω) (lab1 i) (lab1 i) *
          Jmat (B n) (A n) z (Zt n ω) (lab2 m) b ∂(μ' n)) -
        ninv (Fin n) * ∑ i : Fin (p n), ∫ ω, Jmat (B n) (A n) z (Zt n ω) (lab1 i) (lab2 m) *
          Jmat (B n) (A n) z (Zt n ω) (lab1 i) b ∂(μ' n) +
        remRow2 (μ' n) (B n) (A n) z (Zt n) m b) ∧
    ∫ ω, (Xmat (Zt n ω) * Jmat (B n) (A n) z (Zt n ω)) (lab2 m) b ∂(μ' n) =
      -(∫ ω, (Gamd (Jmat (B n) (A n) z (Zt n ω)) * Jmat (B n) (A n) z (Zt n ω)) (lab2 m) b
          ∂(μ' n)) -
        (∫ ω, (Gamo (Jmat (B n) (A n) z (Zt n ω)) * Jmat (B n) (A n) z (Zt n ω)) (lab2 m) b
          ∂(μ' n)) +
        remRow2 (μ' n) (B n) (A n) z (Zt n) m b :=
  ⟨expect_XJ_row2_sum (H.symm_B n) (H.symm_A n) hz (E.meas n) (fun ω a c => (E.law n a c).bdd ω)
      (E.cumulant_two n) m b,
    expect_XJ_row2 (H.symm_B n) (H.symm_A n) hz (E.meas n) (fun ω a c => (E.law n a c).bdd ω)
      (E.cumulant_two n) m b⟩

/-- For a model sequence with truncated entries, the expected second-block
fluctuation is the negative off-diagonal correction plus the row remainder.
The correction equals `n⁻¹ J P₁ J` on that row at every realization. -/
theorem gamma_o_Ups_two (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (E : Entries μ' p Zt χt C4t ct)
    (n : ℕ) {z : ℂ} (hz : 0 < z.im) (m : Fin n) (b : Ix p n) :
    (∫ ω, Ups (B n) (A n) z (Zt n ω) (lab2 m) b ∂(μ' n) =
      -(∫ ω, (Gamo (Jmat (B n) (A n) z (Zt n ω)) * Jmat (B n) (A n) z (Zt n ω)) (lab2 m) b
          ∂(μ' n)) +
        remRow2 (μ' n) (B n) (A n) z (Zt n) m b) ∧
    ∀ ω, (Gamo (Jmat (B n) (A n) z (Zt n ω)) * Jmat (B n) (A n) z (Zt n ω)) (lab2 m) b =
      ninv (Fin n) *
        (Jmat (B n) (A n) z (Zt n ω) * P1 * Jmat (B n) (A n) z (Zt n ω) :
          Matrix (Ix p n) (Ix p n) ℂ) (lab2 m) b :=
  ⟨expect_Ups_row2 (H.symm_B n) (H.symm_A n) hz (E.meas n) (fun ω a c => (E.law n a c).bdd ω)
      (E.cumulant_two n) m b,
    fun ω => Gamo_J_row2 (H.symm_B n) (H.symm_A n) hz (Zt n ω) m b⟩

/-- For a model sequence with truncated entries, the expected first-block
fluctuation is `-n⁻¹ E(J P₂ J)` plus the corresponding row remainder. -/
theorem gamma_o_Ups_one (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (E : Entries μ' p Zt χt C4t ct)
    (n : ℕ) {z : ℂ} (hz : 0 < z.im) (i : Fin (p n)) (b : Ix p n) :
    ∫ ω, Ups (B n) (A n) z (Zt n ω) (lab1 i) b ∂(μ' n) =
      -(ninv (Fin n) * ∫ ω, (Jmat (B n) (A n) z (Zt n ω) * P2 *
          Jmat (B n) (A n) z (Zt n ω) : Matrix (Ix p n) (Ix p n) ℂ) (lab1 i) b ∂(μ' n)) +
        remRow1 (μ' n) (B n) (A n) z (Zt n) i b :=
  expect_Ups_row1 (H.symm_B n) (H.symm_A n) hz (E.meas n) (fun ω a c => (E.law n a c).bdd ω)
    (E.cumulant_two n) i b

end ModelSection

end AnisotropicLocalLaws
