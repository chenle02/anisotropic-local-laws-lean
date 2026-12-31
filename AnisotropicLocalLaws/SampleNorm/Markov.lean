import Mathlib.MeasureTheory.Integral.Bochner.Basic
import AnisotropicLocalLaws.LinearAlgebra.TraceFrobenius
import AnisotropicLocalLaws.SampleNorm.Dilation

/-! # Even trace moments and operator norm tails

`le_opNorm_pow` gives a reverse power norm inequality for Hermitian matrices.
`opNorm_pow_le_trace_even_pow` bounds an even power of the norm by the real trace.
`markov_norm_tail` turns an integrable trace moment into a tail bound.
`sample_norm_fixed_threshold_tail` transfers a family of moment budgets to rectangular matrices.
-/

open scoped Matrix Matrix.Norms.L2Operator BigOperators ComplexInnerProductSpace
open MeasureTheory
open AnisotropicLocalLaws.Frobenius

namespace AnisotropicLocalLaws.NormTail

section HermitianPowers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For every square complex matrix, `‖H^t‖ ≤ ‖H‖^t`. -/
theorem opNorm_pow_le (H : Matrix ι ι ℂ) (t : ℕ) : ‖H ^ t‖ ≤ ‖H‖ ^ t := by
  induction t with
  | zero => simpa using (matrix_identity_norm_le_one (n := ι))
  | succ s ih =>
      rw [pow_succ, pow_succ]
      calc ‖H ^ s * H‖ ≤ ‖H ^ s‖ * ‖H‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ ‖H‖ ^ s * ‖H‖ := mul_le_mul_of_nonneg_right ih (norm_nonneg _)

/-- For Hermitian H, the C*-identity gives `‖H^{2r}‖ = ‖H^r‖²`. -/
theorem opNorm_pow_two_mul (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (r : ℕ) :
    ‖H ^ (2 * r)‖ = ‖H ^ r‖ ^ 2 := by
  have hstar : (H ^ r)ᴴ = H ^ r := hH.pow r
  have hsplit : H ^ (2 * r) = (H ^ r)ᴴ * H ^ r := by
    rw [hstar, ← pow_add]
    congr 1
    ring
  rw [hsplit, Matrix.l2_opNorm_conjTranspose_mul_self, sq]

/-- Iterating the C*-identity along the dyadic exponents. -/
theorem opNorm_pow_two_pow (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (j : ℕ) :
    ‖H ^ (2 ^ j)‖ = ‖H‖ ^ (2 ^ j) := by
  induction j with
  | zero => simp
  | succ i ih =>
      have hstep : (2 : ℕ) ^ (i + 1) = 2 * 2 ^ i := by ring
      rw [hstep, opNorm_pow_two_mul H hH, ih, ← pow_mul, Nat.mul_comm]

/-- For Hermitian H and positive integer m, `‖H‖^m ≤ ‖H^m‖`. -/
theorem le_opNorm_pow (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (m : ℕ) (hm : 1 ≤ m) :
    ‖H‖ ^ m ≤ ‖H ^ m‖ := by
  rcases eq_or_lt_of_le (norm_nonneg H) with h0 | hpos
  · rw [← h0, zero_pow (by omega)]
    exact norm_nonneg _
  · have hmle : m ≤ 2 ^ m := Nat.le_of_lt m.lt_two_pow_self
    have hsum : m + (2 ^ m - m) = 2 ^ m := by omega
    have hsplit : H ^ (2 ^ m) = H ^ m * H ^ (2 ^ m - m) := by rw [← pow_add, hsum]
    have h1 : ‖H‖ ^ (2 ^ m) ≤ ‖H ^ m‖ * ‖H‖ ^ (2 ^ m - m) := by
      calc ‖H‖ ^ (2 ^ m) = ‖H ^ (2 ^ m)‖ := (opNorm_pow_two_pow H hH m).symm
        _ = ‖H ^ m * H ^ (2 ^ m - m)‖ := by rw [hsplit]
        _ ≤ ‖H ^ m‖ * ‖H ^ (2 ^ m - m)‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ ‖H ^ m‖ * ‖H‖ ^ (2 ^ m - m) :=
            mul_le_mul_of_nonneg_left (opNorm_pow_le H _) (norm_nonneg _)
    have h2 : ‖H‖ ^ m * ‖H‖ ^ (2 ^ m - m) = ‖H‖ ^ (2 ^ m) := by rw [← pow_add, hsum]
    have hmul : ‖H‖ ^ m * ‖H‖ ^ (2 ^ m - m) ≤ ‖H ^ m‖ * ‖H‖ ^ (2 ^ m - m) := by
      rw [h2]; exact h1
    exact le_of_mul_le_mul_right hmul (pow_pos hpos _)

end HermitianPowers

section FrobeniusTrace

/-- `Tr(AᴴA)` equals the squared Frobenius norm, viewed as a complex number. -/
theorem trace_conjTranspose_mul_self {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) : Matrix.trace (Aᴴ * A) = (frobSq A : ℂ) := by
  rw [AnisotropicLocalLaws.TraceFrobenius.trace_conjTranspose_mul_eq A A,
    AnisotropicLocalLaws.TraceFrobenius.frobSq_eq_flat A]
  push_cast
  exact Finset.sum_congr rfl fun q _ => Complex.conj_mul' (A q.2 q.1)

/-- The squared operator norm is at most the squared Frobenius norm. -/
theorem opNorm_sq_le_frobSq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) : ‖A‖ ^ 2 ≤ frobSq A := by
  have hrt : ‖A‖ ≤ Real.sqrt (frobSq A) := by
    refine matrix_norm_le_of_energy _ _ (Real.sqrt_nonneg _) ?_
    intro v
    rw [Real.sq_sqrt (frobSq_nonneg A)]
    have hrow : ∀ i : m, ‖(A *ᵥ v) i‖ ^ 2 ≤ (∑ j, ‖A i j‖ ^ 2) * vectorEnergy v := by
      intro i
      have h1 : ‖(A *ᵥ v) i‖ ≤ ∑ j, ‖A i j‖ * ‖v j‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        exact Finset.sum_congr rfl fun j _ => norm_mul _ _
      have h2 : (∑ j, ‖A i j‖ * ‖v j‖) ^ 2 ≤ (∑ j, ‖A i j‖ ^ 2) * (∑ j, ‖v j‖ ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      calc ‖(A *ᵥ v) i‖ ^ 2 ≤ (∑ j, ‖A i j‖ * ‖v j‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ ≤ (∑ j, ‖A i j‖ ^ 2) * (∑ j, ‖v j‖ ^ 2) := h2
        _ = (∑ j, ‖A i j‖ ^ 2) * vectorEnergy v := rfl
    calc vectorEnergy (A *ᵥ v) = ∑ i, ‖(A *ᵥ v) i‖ ^ 2 := rfl
      _ ≤ ∑ i, (∑ j, ‖A i j‖ ^ 2) * vectorEnergy v :=
          Finset.sum_le_sum fun i _ => hrow i
      _ = frobSq A * vectorEnergy v := by rw [← Finset.sum_mul]; rfl
  calc ‖A‖ ^ 2 ≤ Real.sqrt (frobSq A) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hrt 2
    _ = frobSq A := Real.sq_sqrt (frobSq_nonneg A)

end FrobeniusTrace

section EvenTrace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For Hermitian H, `Tr(H^{2m})` equals the squared Frobenius norm of H^m. -/
theorem trace_even_pow_eq_frobSq (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (m : ℕ) :
    Matrix.trace (H ^ (2 * m)) = (frobSq (H ^ m) : ℂ) := by
  have hstar : (H ^ m)ᴴ = H ^ m := hH.pow m
  have hsplit : H ^ (2 * m) = (H ^ m)ᴴ * H ^ m := by
    rw [hstar, ← pow_add]
    congr 1
    ring
  rw [hsplit, trace_conjTranspose_mul_self]

/-- For Hermitian H, the real part of `Tr(H^{2m})` is nonnegative. -/
theorem trace_even_pow_re_nonneg (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (m : ℕ) :
    0 ≤ (Matrix.trace (H ^ (2 * m))).re := by
  rw [trace_even_pow_eq_frobSq H hH m, Complex.ofReal_re]
  exact frobSq_nonneg _

/-- For Hermitian H and `m ≥ 1`, `‖H‖^{2m} ≤ Re Tr(H^{2m})`. -/
theorem opNorm_pow_le_trace_even_pow (H : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (m : ℕ) (hm : 1 ≤ m) : ‖H‖ ^ (2 * m) ≤ (Matrix.trace (H ^ (2 * m))).re := by
  rw [trace_even_pow_eq_frobSq H hH m, Complex.ofReal_re]
  calc ‖H‖ ^ (2 * m) = (‖H‖ ^ m) ^ 2 := by rw [← pow_mul, mul_comm]
    _ ≤ ‖H ^ m‖ ^ 2 := pow_le_pow_left₀ (by positivity) (le_opNorm_pow H hH m hm) 2
    _ ≤ frobSq (H ^ m) := opNorm_sq_le_frobSq _

end EvenTrace

section Markov

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- For Hermitian random matrices and `K > 0`, an integrable even trace moment gives
`K^{2m} P(‖H‖ > K) ≤ E Re Tr(H^{2m})` when `m ≥ 1`. -/
theorem markov_norm_tail (H : Ω → Matrix ι ι ℂ) (hH : ∀ ω, (H ω).IsHermitian)
    (K : ℝ) (hK : 0 < K) (m : ℕ) (hm : 1 ≤ m)
    (hint : Integrable (fun ω => (Matrix.trace (H ω ^ (2 * m))).re) μ) :
    K ^ (2 * m) * μ.real {ω | K < ‖H ω‖}
      ≤ ∫ ω, (Matrix.trace (H ω ^ (2 * m))).re ∂μ := by
  have hnn : 0 ≤ᵐ[μ] fun ω => (Matrix.trace (H ω ^ (2 * m))).re :=
    Filter.Eventually.of_forall fun ω => trace_even_pow_re_nonneg _ (hH ω) m
  have hsub : {ω | K < ‖H ω‖}
      ⊆ {ω | K ^ (2 * m) ≤ (Matrix.trace (H ω ^ (2 * m))).re} := by
    intro ω hω
    have h1 : K ^ (2 * m) ≤ ‖H ω‖ ^ (2 * m) :=
      pow_le_pow_left₀ hK.le (le_of_lt hω) _
    exact h1.trans (opNorm_pow_le_trace_even_pow (H ω) (hH ω) m hm)
  have hmono : μ.real {ω | K < ‖H ω‖}
      ≤ μ.real {ω | K ^ (2 * m) ≤ (Matrix.trace (H ω ^ (2 * m))).re} :=
    measureReal_mono hsub (measure_ne_top μ _)
  calc K ^ (2 * m) * μ.real {ω | K < ‖H ω‖}
      ≤ K ^ (2 * m) * μ.real {ω | K ^ (2 * m) ≤ (Matrix.trace (H ω ^ (2 * m))).re} :=
        mul_le_mul_of_nonneg_left hmono (by positivity)
    _ ≤ ∫ ω, (Matrix.trace (H ω ^ (2 * m))).re ∂μ :=
        mul_meas_ge_le_integral_of_nonneg hnn hint _

/-- A fixed positive K and a family of even trace moment budgets give
`P(‖H‖ > K) ≤ target D` for every D, allowing the moment order to depend on D. -/
theorem fixed_threshold_norm_tail (K : ℝ) (hK : 0 < K)
    (H : Ω → Matrix ι ι ℂ) (hH : ∀ ω, (H ω).IsHermitian)
    (halfExp : ℝ → ℕ) (target : ℝ → ℝ) (hhalf : ∀ D, 1 ≤ halfExp D)
    (hint : ∀ D, Integrable (fun ω => (Matrix.trace (H ω ^ (2 * halfExp D))).re) μ)
    (hmom : ∀ D, ∫ ω, (Matrix.trace (H ω ^ (2 * halfExp D))).re ∂μ
      ≤ target D * K ^ (2 * halfExp D)) :
    ∀ D : ℝ, μ.real {ω | K < ‖H ω‖} ≤ target D := by
  intro D
  have h := (markov_norm_tail H hH K hK (halfExp D) (hhalf D) (hint D)).trans (hmom D)
  have h3 : μ.real {ω | K < ‖H ω‖} * K ^ (2 * halfExp D)
      ≤ target D * K ^ (2 * halfExp D) := by
    rw [mul_comm]; exact h
  exact le_of_mul_le_mul_right h3 (pow_pos hK _)

end Markov

section Sample

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]

/-- A family of integrable even trace moment budgets for the dilation of X gives
`P(‖X‖ > K) ≤ target D` for every D at a fixed positive threshold K. -/
theorem sample_norm_fixed_threshold_tail (K : ℝ) (hK : 0 < K)
    (X : Ω → Matrix n p ℂ) (halfExp : ℝ → ℕ) (target : ℝ → ℝ)
    (hhalf : ∀ D, 1 ≤ halfExp D)
    (hint : ∀ D, Integrable (fun ω =>
      (Matrix.trace (AnisotropicLocalLaws.SampleDilation.dilation (X ω) ^ (2 * halfExp D))).re) μ)
    (hmom : ∀ D, ∫ ω,
        (Matrix.trace (AnisotropicLocalLaws.SampleDilation.dilation (X ω) ^ (2 * halfExp D))).re ∂μ
      ≤ target D * K ^ (2 * halfExp D)) :
    ∀ D : ℝ, μ.real {ω | K < ‖X ω‖} ≤ target D := by
  have hset : {ω | K < ‖X ω‖}
      = {ω | K < ‖AnisotropicLocalLaws.SampleDilation.dilation (X ω)‖} := by
    ext ω
    simp [AnisotropicLocalLaws.SampleDilation.dilation_norm]
  rw [hset]
  exact fixed_threshold_norm_tail K hK _
    (fun ω => AnisotropicLocalLaws.SampleDilation.dilation_isHermitian (X ω)) halfExp target
    hhalf hint hmom

end Sample

end AnisotropicLocalLaws.NormTail
