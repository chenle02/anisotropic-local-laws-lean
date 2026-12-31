import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Independence.Integration
import AnisotropicLocalLaws.LinearAlgebra.BilinearNorm
import AnisotropicLocalLaws.LinearAlgebra.InverseTranspose

/-! # Covariance, cancellation, and entry derivative identities

`Gam` defines the covariance map, and `Jmat` defines the linearized resolvent.
`T_derivative` differentiates a normalized weighted residual trace along an entry.
`Q_derivative` gives the matrix derivative of the associated averaged expression.
-/


open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]

/-- The index set `I₁ ∪ I₂ ∪ I₃`. -/
abbrev Idx (p n : Type*) := p ⊕ (n ⊕ n)

/-- The label `i ∈ I₁`. -/
abbrev lab1 (i : p) : Idx p n := Sum.inl i

/-- The label `μ ∈ I₂`. -/
abbrev lab2 (μ : n) : Idx p n := Sum.inr (Sum.inl μ)

/-- `1/n`. -/
noncomputable def ninv (n : Type*) [Fintype n] : ℂ := (Fintype.card n : ℂ)⁻¹

/-- `D_{μ i} = e_μ e_iᵀ + e_i e_μᵀ`. -/
abbrev Dmat (μ : n) (i : p) : Matrix (Idx p n) (Idx p n) ℂ := realEntryPerturbation μ i

/-- The projection `P₁`. -/
def P1 : Matrix (Idx p n) (Idx p n) ℂ := Matrix.fromBlocks 1 0 0 0

/-- The projection `P₂`. -/
def P2 : Matrix (Idx p n) (Idx p n) ℂ :=
  Matrix.fromBlocks 0 0 0 (Matrix.fromBlocks 1 0 0 0)

/-- The normalized covariance map, including trace and transpose channels. -/
noncomputable def Gam (K : Matrix (Idx p n) (Idx p n) ℂ) : Matrix (Idx p n) (Idx p n) ℂ :=
  ninv n • traceChannels K + ninv n • transposeChannels K

/-- The covariance map is the normalized sum of contractions by entry perturbation matrices. -/
theorem Gam_eq_sum (K : Matrix (Idx p n) (Idx p n) ℂ) :
    Gam K = ninv n • ∑ μ : n, ∑ i : p, Dmat μ i * K * Dmat μ i :=
  (normalized_real_indexed_covariance K (ninv n)).symm

theorem Gam_add (K K' : Matrix (Idx p n) (Idx p n) ℂ) : Gam (K + K') = Gam K + Gam K' := by
  simp only [Gam_eq_sum, mul_add, add_mul, Finset.sum_add_distrib, smul_add]

theorem Gam_smul (c : ℝ) (K : Matrix (Idx p n) (Idx p n) ℂ) : Gam (c • K) = c • Gam K := by
  simp only [Gam_eq_sum, Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum]
  rw [smul_comm]

/-- `Γ` as a continuous real-linear map. -/
noncomputable def GamL : Matrix (Idx p n) (Idx p n) ℂ →L[ℝ] Matrix (Idx p n) (Idx p n) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := Gam, map_add' := Gam_add, map_smul' := Gam_smul }

@[simp]
theorem GamL_apply (K : Matrix (Idx p n) (Idx p n) ℂ) : GamL K = Gam K := rfl

/-- `Tr(Γ[K]K') = Tr(KΓ[K'])`. -/
theorem trace_Gam_mul (K K' : Matrix (Idx p n) (Idx p n) ℂ) :
    Matrix.trace (Gam K * K') = Matrix.trace (K * Gam K') := by
  simp only [Gam_eq_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
    Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum]
  congr 1
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, mul_assoc, Matrix.trace_mul_comm]
  simp only [mul_assoc]

/-- The block form of `Γ` in terms of the two projections. -/
theorem Gam_eq_proj (K : Matrix (Idx p n) (Idx p n) ℂ) :
    Gam K = ninv n • (Matrix.trace (P2 * K) • P1 + Matrix.trace (P1 * K) • P2 +
      P1 * Kᵀ * P2 + P2 * Kᵀ * P1) := by
  rw [Gam, ← smul_add]
  congr 1
  ext (a | a | a) (b | b | b) <;>
    simp [traceChannels, transposeChannels, P1, P2, Matrix.trace, Matrix.mul_apply,
      Matrix.fromBlocks, Matrix.one_apply, Matrix.diagonal_apply, Fintype.sum_sum_type]

section Resolvent
variable (B : Matrix p p ℝ) (A : Matrix n n ℝ) (z : ℂ) (F : Matrix (Idx p n) (Idx p n) ℂ)

/-- `J = L(z)⁻¹`. -/
noncomputable def Jmat (Z : Matrix n p ℝ) : Matrix (Idx p n) (Idx p n) ℂ :=
  (originalPencil (B.map Complex.ofReal) (A.map Complex.ofReal) (Z.map Complex.ofReal) z)⁻¹

/-- `X = L - L₀`. -/
def Xmat (Z : Matrix n p ℝ) : Matrix (Idx p n) (Idx p n) ℂ :=
  realNoiseMatrix (Z.map Complex.ofReal)

/-- `L₀`, the pencil at `Z = 0`. -/
def L0 : Matrix (Idx p n) (Idx p n) ℂ :=
  originalPencil (B.map Complex.ofReal) (A.map Complex.ofReal) 0 z

/-- `Υ° = XJ + Γ[J]J`. -/
noncomputable def Upso (Z : Matrix n p ℝ) : Matrix (Idx p n) (Idx p n) ℂ :=
  Xmat Z * Jmat B A z Z + Gam (Jmat B A z Z) * Jmat B A z Z

/-- `𝒯 = n⁻¹ Tr(F Υ°)`. -/
noncomputable def Tcal (Z : Matrix n p ℝ) : ℂ := ninv n * Matrix.trace (F * Upso B A z Z)

/-- `Q = n⁻¹ J (F X + F Γ[J] + Γ[J F]) J`. -/
noncomputable def Qmat (Z : Matrix n p ℝ) : Matrix (Idx p n) (Idx p n) ℂ :=
  ninv n • (Jmat B A z Z * (F * Xmat Z + F * Gam (Jmat B A z Z) + Gam (Jmat B A z Z * F)) *
    Jmat B A z Z)

/-- `y_{μ i} = Tr(F D_{μ i} J)`. -/
noncomputable def ycoef (Z : Matrix n p ℝ) (μ : n) (i : p) : ℂ :=
  Matrix.trace (F * Dmat μ i * Jmat B A z Z)

/-- `R'^{μ i} = -n⁻¹ J (F Γ[J D J] + Γ[J D J F]) J`. -/
noncomputable def Rprime (Z : Matrix n p ℝ) (μ : n) (i : p) : Matrix (Idx p n) (Idx p n) ℂ :=
  -(ninv n • (Jmat B A z Z * (F * Gam (Jmat B A z Z * Dmat μ i * Jmat B A z Z) +
    Gam (Jmat B A z Z * Dmat μ i * Jmat B A z Z * F)) * Jmat B A z Z))

/-- `R^{μ i} = n⁻¹ J (F D - F Γ[J D J] - Γ[J D J F]) J`. -/
noncomputable def Rmat (Z : Matrix n p ℝ) (μ : n) (i : p) : Matrix (Idx p n) (Idx p n) ℂ :=
  ninv n • (Jmat B A z Z * (F * Dmat μ i - F * Gam (Jmat B A z Z * Dmat μ i * Jmat B A z Z) -
    Gam (Jmat B A z Z * Dmat μ i * Jmat B A z Z * F)) * Jmat B A z Z)

/-- The noise matrix is the sum of entry values times their symmetric perturbations. -/
theorem Xmat_eq_sum (Z : Matrix n p ℝ) :
    Xmat Z = ∑ μ : n, ∑ i : p, (Z μ i : ℂ) • (Dmat μ i : Matrix (Idx p n) (Idx p n) ℂ) :=
  (real_entry_matrix_sum (Z.map Complex.ofReal)).symm

omit [Fintype p] in
/-- The splitting `L = L₀ + X`. -/
theorem pencil_split (Z : Matrix n p ℝ) :
    originalPencil (B.map Complex.ofReal) (A.map Complex.ofReal) (Z.map Complex.ofReal) z =
      L0 B A z + Xmat Z := by
  ext (a | a | a) (b | b | b) <;>
    simp [L0, Xmat, realNoiseMatrix, originalPencil, rowPair, colPair, auxiliaryBlock]

variable {B A z}

/-- Multiplying the noise by the resolvent gives the identity minus the deterministic
pencil part times the resolvent. -/
theorem X_mul_J (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) :
    Xmat Z * Jmat B A z Z = 1 - L0 B A z * Jmat B A z Z := by
  have hu := (real_pencil_inverse_symmetric B A Z z hB hA hz).1
  have h := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  rw [eq_sub_iff_add_eq, add_comm, ← add_mul, ← pencil_split]
  exact h

theorem J_symm (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) :
    (Jmat B A z Z)ᵀ = Jmat B A z Z :=
  (real_pencil_inverse_symmetric B A Z z hB hA hz).2

/-- Along a real entry line, the resolvent derivative is `-J*D*J` at every entry value. -/
theorem J_hasDerivAt (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ)
    (μ : n) (i : p) (h : ℝ) :
    HasDerivAt (fun t => Jmat B A z (replaceRealEntry Z μ i t))
      (-Jmat B A z (replaceRealEntry Z μ i h) * Dmat μ i *
        Jmat B A z (replaceRealEntry Z μ i h)) h :=
  real_originalPencil_inverse_hasDerivAt_entry B A Z z hB hA hz μ i h

theorem X_hasDerivAt (Z : Matrix n p ℝ) (μ : n) (i : p) (h : ℝ) :
    HasDerivAt (fun t => (Xmat (replaceRealEntry Z μ i t) : Matrix (Idx p n) (Idx p n) ℂ))
      (Dmat μ i) h := by
  have e : ∀ t : ℝ, (Xmat (replaceRealEntry Z μ i t) : Matrix (Idx p n) (Idx p n) ℂ) =
      Xmat Z + (t - Z μ i) • (Dmat μ i : Matrix (Idx p n) (Idx p n) ℂ) := by
    intro t
    have h1 := originalPencil_replace_affine (0 : Matrix p p ℝ) (0 : Matrix n n ℝ) Z 0 μ i t
    rw [pencil_split, pencil_split, add_assoc] at h1
    exact add_left_cancel h1
  simp_rw [e]
  simpa using (((hasDerivAt_id h).sub_const (Z μ i)).smul_const
    (Dmat μ i : Matrix (Idx p n) (Idx p n) ℂ)).const_add (Xmat Z)

/-! ### Traces and bilinear forms of entry perturbations -/

theorem trace_mul_single'
    (M : Matrix (Idx p n) (Idx p n) ℂ) (μ : n) (i : p) :
    Matrix.trace (M * Dmat μ i) = M (lab1 i) (lab2 μ) + M (lab2 μ) (lab1 i) := by
  simp [realEntryPerturbation, mul_add, Matrix.trace_add, Matrix.trace_mul_single]
  ring

theorem form_D (M N : Matrix (Idx p n) (Idx p n) ℂ) (x y : Idx p n → ℂ) (μ : n) (i : p) :
    x ⬝ᵥ ((M * Dmat μ i * N) *ᵥ y) =
      (x ᵥ* M) (lab2 μ) * (N *ᵥ y) (lab1 i) + (x ᵥ* M) (lab1 i) * (N *ᵥ y) (lab2 μ) := by
  have h : (M * Dmat μ i * N) *ᵥ y = M *ᵥ (Dmat μ i *ᵥ (N *ᵥ y)) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_assoc]
  rw [h, Matrix.dotProduct_mulVec, Dmat, realEntryPerturbation, Matrix.add_mulVec,
    dotProduct_add, Matrix.single_mulVec, Matrix.single_mulVec]
  have e : ∀ (a : Idx p n) (v : ℂ), Function.update (0 : Idx p n → ℂ) a v = Pi.single a v :=
    fun _ _ => rfl
  simp only [e, dotProduct_single, one_mul]
  ring

omit [Fintype p] [Fintype n] in
theorem D_symm (μ : n) (i : p) :
    (Dmat μ i : Matrix (Idx p n) (Idx p n) ℂ)ᵀ = Dmat μ i := by
  simp [realEntryPerturbation, Matrix.transpose_add, Matrix.transpose_single, add_comm]

/-! ### Covariance cancellations -/

/-- The normalized sum of derivatives of `D*J` is `-Gam[J]*J`. -/
theorem cancellation_a (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) :
    ninv n • ∑ μ : n, ∑ i : p,
        deriv (fun t => Dmat μ i * Jmat B A z (replaceRealEntry Z μ i t)) (Z μ i) =
      -(Gam (Jmat B A z Z) * Jmat B A z Z) := by
  have h : ∀ (μ : n) (i : p),
      deriv (fun t => Dmat μ i * Jmat B A z (replaceRealEntry Z μ i t)) (Z μ i) =
        -(Dmat μ i * Jmat B A z Z * Dmat μ i * Jmat B A z Z) := by
    intro μ i
    have := ((J_hasDerivAt hB hA hz Z μ i (Z μ i)).const_mul (Dmat μ i)).deriv
    rw [this, replaceRealEntry_original]
    simp only [neg_mul, mul_neg, mul_assoc]
  simp only [h, Finset.sum_neg_distrib, smul_neg, Gam_eq_sum, Matrix.smul_mul, Finset.sum_mul]

/-- The normalized sum of entry-coefficient derivatives is the negative weighted
trace of `Gam[J]*J`. -/
theorem cancellation_b (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) :
    ninv n * ∑ μ : n, ∑ i : p,
        deriv (fun t => ycoef B A z F (replaceRealEntry Z μ i t) μ i) (Z μ i) =
      -Matrix.trace (F * Gam (Jmat B A z Z) * Jmat B A z Z) := by
  let tr := (Matrix.traceLinearMap (Idx p n) ℝ ℂ).toContinuousLinearMap
  have h : ∀ (μ : n) (i : p),
      deriv (fun t => ycoef B A z F (replaceRealEntry Z μ i t) μ i) (Z μ i) =
        -Matrix.trace (F * (Dmat μ i * Jmat B A z Z * Dmat μ i * Jmat B A z Z)) := by
    intro μ i
    have h1 := tr.hasFDerivAt.comp_hasDerivAt (Z μ i)
      ((J_hasDerivAt hB hA hz Z μ i (Z μ i)).const_mul (F * Dmat μ i))
    have h2 : deriv (fun t => ycoef B A z F (replaceRealEntry Z μ i t) μ i) (Z μ i) =
        Matrix.trace (F * Dmat μ i * (-Jmat B A z (replaceRealEntry Z μ i (Z μ i)) * Dmat μ i *
          Jmat B A z (replaceRealEntry Z μ i (Z μ i)))) := h1.deriv
    rw [h2, replaceRealEntry_original]
    simp only [neg_mul, mul_neg, Matrix.trace_neg, mul_assoc]
  simp only [h, Finset.sum_neg_distrib, mul_neg, Gam_eq_sum, Matrix.smul_mul, Matrix.mul_smul,
    Finset.sum_mul, Finset.mul_sum, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul, mul_assoc]

/-- The normalized sum of derivatives of `J*F*D*J` is the sum of two negative
covariance products. -/
theorem cancellation_c (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) :
    ninv n • ∑ μ : n, ∑ i : p,
        deriv (fun t => Jmat B A z (replaceRealEntry Z μ i t) * F * Dmat μ i *
          Jmat B A z (replaceRealEntry Z μ i t)) (Z μ i) =
      -(Jmat B A z Z * F * Gam (Jmat B A z Z) * Jmat B A z Z) -
        Jmat B A z Z * Gam (Jmat B A z Z * F) * Jmat B A z Z := by
  have h : ∀ (μ : n) (i : p),
      deriv (fun t => Jmat B A z (replaceRealEntry Z μ i t) * F * Dmat μ i *
          Jmat B A z (replaceRealEntry Z μ i t)) (Z μ i) =
        -(Jmat B A z Z * F * (Dmat μ i * Jmat B A z Z * Dmat μ i) * Jmat B A z Z) -
          Jmat B A z Z * (Dmat μ i * (Jmat B A z Z * F) * Dmat μ i) * Jmat B A z Z := by
    intro μ i
    have hJ := J_hasDerivAt hB hA hz Z μ i (Z μ i)
    have := (((hJ.mul_const F).mul_const (Dmat μ i)).fun_mul hJ).deriv
    rw [this, replaceRealEntry_original]
    simp only [neg_mul, mul_neg, mul_assoc]
    abel
  simp only [h, Finset.sum_sub_distrib, Finset.sum_neg_distrib, smul_sub, smul_neg, Gam_eq_sum,
    Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum]

/-! ### Weighted trace and averaged matrix derivatives -/

/-- The weighted residual trace splits into entry coefficients and a covariance trace. -/
theorem T_expansion (Z : Matrix n p ℝ) :
    Tcal B A z F Z = ninv n * ∑ μ : n, ∑ i : p, (Z μ i : ℂ) * ycoef B A z F Z μ i +
      ninv n * Matrix.trace (F * Gam (Jmat B A z Z) * Jmat B A z Z) := by
  rw [Tcal, Upso, Xmat_eq_sum, ← mul_add]
  simp only [mul_add, Matrix.trace_add, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ycoef, mul_assoc]

/-- The entry coefficient is the sum of the two selected off-diagonal entries of `J*F`. -/
theorem ycoef_eq (Z : Matrix n p ℝ) (μ : n) (i : p) :
    ycoef B A z F Z μ i =
      (Jmat B A z Z * F) (lab1 i) (lab2 μ) + (Jmat B A z Z * F) (lab2 μ) (lab1 i) := by
  rw [ycoef, Matrix.trace_mul_comm, ← mul_assoc, trace_mul_single']

/-- The averaged matrix expression can be written using the resolvent, deterministic
pencil, and covariance map, eliminating the noise matrix. -/
theorem Q_J_only (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) :
    Qmat B A z F Z = ninv n • (Jmat B A z Z * F - Jmat B A z Z * F * L0 B A z * Jmat B A z Z +
      Jmat B A z Z * F * Gam (Jmat B A z Z) * Jmat B A z Z +
      Jmat B A z Z * Gam (Jmat B A z Z * F) * Jmat B A z Z) := by
  have h : Jmat B A z Z * F * Xmat Z * Jmat B A z Z =
      Jmat B A z Z * F - Jmat B A z Z * F * L0 B A z * Jmat B A z Z := by
    rw [mul_assoc, X_mul_J hB hA hz, mul_sub, mul_one, ← mul_assoc]
  rw [Qmat, ← h]
  simp only [mul_add, add_mul, mul_assoc]

omit [DecidableEq n] in
theorem ninv_real_smul {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E]
    [IsScalarTower ℝ ℂ E] (v : E) : ((Fintype.card n : ℝ)⁻¹) • v = ninv n • v := by
  rw [← smul_one_smul ℂ ((Fintype.card n : ℝ)⁻¹) v]
  congr 1
  simp [ninv]

theorem averagedQ_eq (Z : Matrix n p ℝ) :
    averagedQ (Fintype.card n : ℝ)⁻¹ GamL F (Xmat Z) (Jmat B A z Z) = Qmat B A z F Z := by
  rw [averagedQ, ninv_real_smul]
  rfl

/-- The derivative of the normalized weighted trace is its entry coefficient minus
the two selected entries of the averaged matrix expression. -/
theorem T_derivative (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ)
    (μ : n) (i : p) :
    HasDerivAt (fun t => Tcal B A z F (replaceRealEntry Z μ i t))
      (ninv n * ycoef B A z F Z μ i - Qmat B A z F Z (lab1 i) (lab2 μ) -
        Qmat B A z F Z (lab2 μ) (lab1 i)) (Z μ i) := by
  have h := averaged_trace_hasDerivAt (Fintype.card n : ℝ)⁻¹ (GamL (p := p) (n := n))
    (fun R U => trace_Gam_mul R U) F (Dmat μ i) (Z μ i)
    (X_hasDerivAt Z μ i (Z μ i)) (J_hasDerivAt hB hA hz Z μ i (Z μ i))
  simp only [replaceRealEntry_original, averagedQ_eq, ninv_real_smul] at h
  convert h using 1
  · funext t
    rw [Tcal, Matrix.trace_mul_comm]
    rfl
  · rw [Matrix.trace_mul_comm (Dmat μ i) (Qmat B A z F Z), trace_mul_single', smul_eq_mul,
      ycoef, mul_assoc, Matrix.trace_mul_comm F]
    ring

/-- The averaged matrix expression has derivative `-J*D*Q - Q*D*J + R` along one entry. -/
theorem Q_derivative (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ)
    (μ : n) (i : p) :
    HasDerivAt (fun t => Qmat B A z F (replaceRealEntry Z μ i t))
      (-(Jmat B A z Z * Dmat μ i * Qmat B A z F Z) - Qmat B A z F Z * Dmat μ i * Jmat B A z Z +
        Rmat B A z F Z μ i) (Z μ i) := by
  have h := averagedQ_hasDerivAt (Fintype.card n : ℝ)⁻¹ (GamL (p := p) (n := n)) F (Dmat μ i)
    (Z μ i) (X_hasDerivAt Z μ i (Z μ i)) (J_hasDerivAt hB hA hz Z μ i (Z μ i))
  simp only [replaceRealEntry_original, averagedQ_eq, ninv_real_smul, GamL_apply] at h
  simpa only [Rmat, neg_mul] using h

/-- The entry derivative of a bilinear averaged expression has four endpoint terms
and the bilinear remainder `R`. -/
theorem Q_derivative_form (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ)
    (μ : n) (i : p) (x y : Idx p n → ℂ) :
    HasDerivAt (fun t => x ⬝ᵥ (Qmat B A z F (replaceRealEntry Z μ i t) *ᵥ y))
      (-((x ᵥ* Jmat B A z Z) (lab2 μ) * (Qmat B A z F Z *ᵥ y) (lab1 i)) -
        (x ᵥ* Jmat B A z Z) (lab1 i) * (Qmat B A z F Z *ᵥ y) (lab2 μ) -
        (x ᵥ* Qmat B A z F Z) (lab2 μ) * (Jmat B A z Z *ᵥ y) (lab1 i) -
        (x ᵥ* Qmat B A z F Z) (lab1 i) * (Jmat B A z Z *ᵥ y) (lab2 μ) +
        x ⬝ᵥ (Rmat B A z F Z μ i *ᵥ y)) (Z μ i) := by
  let φ : Matrix (Idx p n) (Idx p n) ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun M => x ⬝ᵥ (M *ᵥ y)
      map_add' := fun M N => by simp [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c M => by simp [Matrix.smul_mulVec, dotProduct_smul] }
  have h := φ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (Z μ i)
    (Q_derivative F hB hA hz Z μ i)
  refine h.congr_deriv ?_
  change x ⬝ᵥ ((-(Jmat B A z Z * Dmat μ i * Qmat B A z F Z) -
    Qmat B A z F Z * Dmat μ i * Jmat B A z Z + Rmat B A z F Z μ i) *ᵥ y) = _
  rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.neg_mulVec, dotProduct_add, dotProduct_sub,
    dotProduct_neg, form_D, form_D]
  ring

/-- `R = n⁻¹ s + R'` with `s = J F D J`. -/
theorem R_split (Z : Matrix n p ℝ) (μ : n) (i : p) :
    Rmat B A z F Z μ i =
      ninv n • (Jmat B A z Z * F * Dmat μ i * Jmat B A z Z) + Rprime B A z F Z μ i := by
  rw [Rmat, Rprime, ← smul_neg, ← smul_add]
  congr 1
  simp only [mul_sub, sub_mul, mul_add, add_mul, mul_assoc]
  abel

/-! ### Derivative of the covariance-corrected pencil -/

/-- The deterministic pencil minus the covariance, multiplied by the resolvent. -/
noncomputable def Kmat (B : Matrix p p ℝ) (A : Matrix n n ℝ) (z : ℂ) (Z : Matrix n p ℝ) :
    Matrix (Idx p n) (Idx p n) ℂ :=
  (L0 B A z - Gam (Jmat B A z Z)) * Jmat B A z Z

/-- The entry derivative is `-K*D*J + Gam[J*D*J]*J`. -/
theorem K_derivative (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ)
    (μ : n) (i : p) :
    HasDerivAt (fun t => Kmat B A z (replaceRealEntry Z μ i t))
      (-(Kmat B A z Z * Dmat μ i * Jmat B A z Z) +
        Gam (Jmat B A z Z * Dmat μ i * Jmat B A z Z) * Jmat B A z Z) (Z μ i) := by
  have hJ := J_hasDerivAt hB hA hz Z μ i (Z μ i)
  have hG := (GamL (p := p) (n := n)).hasFDerivAt.comp_hasDerivAt (Z μ i) hJ
  have h := (hG.const_sub (L0 B A z)).fun_mul hJ
  refine h.congr_deriv ?_
  simp only [Function.comp_apply, replaceRealEntry_original, neg_mul, map_neg, GamL_apply,
    Kmat, neg_neg, mul_neg, mul_assoc]
  abel

/-! ### Expansion of the derivative remainder -/

/-- A sum of eight scalar products associated with an ordered pair of block projections. -/
noncomputable def rpair (Ps Pt J : Matrix (Idx p n) (Idx p n) ℂ) (x y : Idx p n → ℂ)
    (μ : n) (i : p) : ℂ :=
  ((J * Ps * J) (lab1 i) (lab2 μ) + (J * Ps * J) (lab2 μ) (lab1 i)) *
      (x ⬝ᵥ ((J * F * Pt * J) *ᵥ y)) +
    ((J * F * Ps * J) (lab1 i) (lab2 μ) + (J * F * Ps * J) (lab2 μ) (lab1 i)) *
      (x ⬝ᵥ ((J * Pt * J) *ᵥ y)) +
    ((x ᵥ* (J * F * Pt * J)) (lab2 μ) * ((J * Ps * J) *ᵥ y) (lab1 i) +
      (x ᵥ* (J * F * Pt * J)) (lab1 i) * ((J * Ps * J) *ᵥ y) (lab2 μ)) +
    ((x ᵥ* (J * Pt * Fᵀ * J)) (lab2 μ) * ((J * Ps * J) *ᵥ y) (lab1 i) +
      (x ᵥ* (J * Pt * Fᵀ * J)) (lab1 i) * ((J * Ps * J) *ᵥ y) (lab2 μ))

/-- The bilinear remainder `Rprime`, scaled by minus the squared dimension, is the
sum of the two ordered projection-pair expressions. -/
theorem R_prime (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ)
    (μ : n) (i : p) (x y : Idx p n → ℂ) :
    -(Fintype.card n : ℂ) ^ 2 * (x ⬝ᵥ (Rprime B A z F Z μ i *ᵥ y)) =
      rpair F P1 P2 (Jmat B A z Z) x y μ i + rpair F P2 P1 (Jmat B A z Z) x y μ i := by
  have hn : (Fintype.card n : ℂ) ≠ 0 := by
    have : Nonempty n := ⟨μ⟩
    exact_mod_cast Fintype.card_ne_zero
  have hJ := J_symm hB hA hz Z
  set J := Jmat B A z Z with hJdef
  have t1 : ∀ P : Matrix (Idx p n) (Idx p n) ℂ, Matrix.trace (P * (J * Dmat μ i * J)) =
      (J * P * J) (lab1 i) (lab2 μ) + (J * P * J) (lab2 μ) (lab1 i) := by
    intro P
    rw [← trace_mul_single', ← mul_assoc, Matrix.trace_mul_comm]
    simp only [mul_assoc]
  have t2 : ∀ P : Matrix (Idx p n) (Idx p n) ℂ, Matrix.trace (P * (J * Dmat μ i * J * F)) =
      (J * F * P * J) (lab1 i) (lab2 μ) + (J * F * P * J) (lab2 μ) (lab1 i) := by
    intro P
    rw [← trace_mul_single', Matrix.trace_mul_comm]
    have : J * Dmat μ i * J * F * P = (J * Dmat μ i) * (J * F * P) := by simp only [mul_assoc]
    rw [this, Matrix.trace_mul_comm]
    simp only [mul_assoc]
  have s1 : (J * Dmat μ i * J)ᵀ = J * Dmat μ i * J := by
    simp only [Matrix.transpose_mul, hJ, D_symm, mul_assoc]
  have s2 : (J * Dmat μ i * J * F)ᵀ = Fᵀ * (J * Dmat μ i * J) := by
    rw [Matrix.transpose_mul, s1]
  have key : Rprime B A z F Z μ i = -(ninv n ^ 2) •
      ((Matrix.trace (P2 * (J * Dmat μ i * J)) • (J * F * P1 * J) +
        Matrix.trace (P1 * (J * Dmat μ i * J)) • (J * F * P2 * J) +
        J * F * P1 * J * Dmat μ i * (J * P2 * J) + J * F * P2 * J * Dmat μ i * (J * P1 * J)) +
       (Matrix.trace (P2 * (J * Dmat μ i * J * F)) • (J * P1 * J) +
        Matrix.trace (P1 * (J * Dmat μ i * J * F)) • (J * P2 * J) +
        J * P1 * Fᵀ * J * Dmat μ i * (J * P2 * J) +
        J * P2 * Fᵀ * J * Dmat μ i * (J * P1 * J))) := by
    rw [Rprime, ← hJdef, Gam_eq_proj, Gam_eq_proj, s1, s2, neg_smul, pow_two, ← smul_smul]
    congr 2
    simp only [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, mul_add, add_mul, mul_assoc]
  rw [key]
  simp only [Matrix.smul_mulVec, dotProduct_smul, Matrix.add_mulVec, dotProduct_add, form_D,
    t1, t2, smul_eq_mul, rpair, ninv]
  field_simp
  ring


end Resolvent

end AnisotropicLocalLaws
