import AnisotropicLocalLaws.Comparison.DerivativeAlgebra

/-! # Entry derivatives of diagonal and averaged resolvents

`abs_iteratedDeriv_im_J_le` bounds entry derivatives of a diagonal imaginary part.
`norm_iteratedDeriv_mn_succ_le` bounds positive-order derivatives of the normalized trace.
Both bounds use diagonal imaginary parts and a bound on all resolvent entries.
-/


open Finset
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section Words
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]

/-- `(M D N)_{xy} = M_{xμ} N_{iy} + M_{xi} N_{μy}`. -/
theorem mul_Dmat_mul_apply (M N : Matrix (Idx p n) (Idx p n) ℂ) (μ : n) (i : p) (x y : Idx p n) :
    (M * Dmat μ i * N : Matrix (Idx p n) (Idx p n) ℂ) x y =
      M x (lab2 μ) * N (lab1 i) y + M x (lab1 i) * N (lab2 μ) y := by
  rw [entry_form (M * Dmat μ i * N) x y, form_D, entry_right, entry_right, entry_left, entry_left,
    ← entry_form, ← entry_form, ← entry_form, ← entry_form]

/-- `Tr (D X) = X_{iμ} + X_{μi}`. -/
theorem trace_Dmat_mul (X : Matrix (Idx p n) (Idx p n) ℂ) (μ : n) (i : p) :
    Matrix.trace (Dmat μ i * X) = X (lab2 μ) (lab1 i) + X (lab1 i) (lab2 μ) := by
  simp [realEntryPerturbation, Matrix.add_mul, Matrix.trace_add, Matrix.trace_single_mul]

variable {J : Matrix (Idx p n) (Idx p n) ℂ} {b K : ℝ} {μ : n} {i : p}

/-- `(J D)^j M` on a set of labels that contains `i` and `μ`. -/
theorem left_word_le (hb : ∀ a c, ‖J a c‖ ≤ b) {T : Set (Idx p n)} (hi : lab1 i ∈ T)
    (hμ : lab2 μ ∈ T) {M : Matrix (Idx p n) (Idx p n) ℂ}
    (hM : ∀ x ∈ T, ∀ y ∈ T, ‖M x y‖ ≤ K) (j : ℕ) :
    ∀ x ∈ T, ∀ y ∈ T, ‖((J * Dmat μ i) ^ j * M) x y‖ ≤ (2 * b) ^ j * K := by
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb (lab1 i) (lab1 i))
  induction j with
  | zero => simpa using hM
  | succ j ih =>
    intro x hx y hy
    rw [pow_succ', mul_assoc (J * Dmat μ i), mul_Dmat_mul_apply]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    calc _ ≤ b * ((2 * b) ^ j * K) + b * ((2 * b) ^ j * K) :=
          add_le_add (mul_le_mul (hb _ _) (ih _ hi y hy) (norm_nonneg _) hb0)
            (mul_le_mul (hb _ _) (ih _ hμ y hy) (norm_nonneg _) hb0)
      _ = _ := by rw [pow_succ]; ring

/-- `M (D J*)^j` on a set of labels that contains `i` and `μ`. -/
theorem right_word_le (hb : ∀ a c, ‖J a c‖ ≤ b) {T : Set (Idx p n)} (hi : lab1 i ∈ T)
    (hμ : lab2 μ ∈ T) {M : Matrix (Idx p n) (Idx p n) ℂ}
    (hM : ∀ x ∈ T, ∀ y ∈ T, ‖M x y‖ ≤ K) (j : ℕ) :
    ∀ x ∈ T, ∀ y ∈ T, ‖(M * (Dmat μ i * Jᴴ) ^ j) x y‖ ≤ (2 * b) ^ j * K := by
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb (lab1 i) (lab1 i))
  have hb' : ∀ a c, ‖Jᴴ a c‖ ≤ b := fun a c => by
    rw [Matrix.conjTranspose_apply, norm_star]; exact hb c a
  induction j with
  | zero => simpa using hM
  | succ j ih =>
    intro x hx y hy
    rw [pow_succ, ← mul_assoc, ← mul_assoc, mul_Dmat_mul_apply]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    calc _ ≤ (2 * b) ^ j * K * b + (2 * b) ^ j * K * b :=
          add_le_add (mul_le_mul (ih x hx _ hμ) (hb' _ _) (norm_nonneg _)
            ((norm_nonneg _).trans (ih x hx _ hμ)))
            (mul_le_mul (ih x hx _ hi) (hb' _ _) (norm_nonneg _)
            ((norm_nonneg _).trans (ih x hx _ hi)))
      _ = _ := by rw [pow_succ]; ring

end Words

section Deriv
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ} {z : ℂ}

/-- The diagonal of `Im [J (D J)^k]`: `≤ (k+1) (2b)^k max(v_a, v_i, v_μ)`. -/
theorem abs_im_word_diag_le (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ)
    (μ : n) (i : p) (a : Idx p n) {b : ℝ} (hb : ∀ x y, ‖Jmat B A z Z x y‖ ≤ b) (k : ℕ) :
    |((Jmat B A z Z * (Dmat μ i * Jmat B A z Z) ^ k) a a).im| ≤
      (k + 1) * (2 * b) ^ k * max (Jmat B A z Z a a).im
        (max (Jmat B A z Z (lab1 i) (lab1 i)).im (Jmat B A z Z (lab2 μ) (lab2 μ)).im) := by
  set V := max (Jmat B A z Z a a).im
    (max (Jmat B A z Z (lab1 i) (lab1 i)).im (Jmat B A z Z (lab2 μ) (lab2 μ)).im) with hV
  let T : Set (Idx p n) := {x | x = a ∨ x = lab1 i ∨ x = lab2 μ}
  have hv0 := im_J_diag_nonneg hB hA hz Z
  have hT : ∀ x ∈ T, (Jmat B A z Z x x).im ≤ V := by
    rintro x (rfl | rfl | rfl)
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have hV0 : 0 ≤ V := (hv0 a).trans (le_max_left _ _)
  have hM : ∀ x ∈ T, ∀ y ∈ T, ‖matrixImaginaryPart (Jmat B A z Z) x y‖ ≤ V := fun x hx y hy =>
    (norm_imPart_J_le hB hA hz Z x y).trans (sqrt_mul_le_of_le (hv0 y) hV0 (hT x hx) (hT y hy))
  have hi : lab1 i ∈ T := Or.inr (Or.inl rfl)
  have hμ : lab2 μ ∈ T := Or.inr (Or.inr rfl)
  have ha : a ∈ T := Or.inl rfl
  have e := congrFun (congrFun (im_word_eq_sum (Jmat B A z Z) (Dmat μ i)
    (Dmat_conjTranspose μ i) k) a) a
  rw [imPart_diag, Matrix.sum_apply] at e
  rw [← Real.norm_eq_abs, ← Complex.norm_real, e]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => (2 * b) ^ k * V) fun j hj => ?_).trans
    (le_of_eq ?_))
  · have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
    refine (right_word_le hb hi hμ (left_word_le hb hi hμ hM j) (k - j) a ha a ha).trans
      (le_of_eq ?_)
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hjk]
  · rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

/-- `t ↦ Im J_{aa}` as a bounded real-linear image of `J`. -/
noncomputable def imDiagCLM (a : Idx p n) : Matrix (Idx p n) (Idx p n) ℂ →L[ℝ] ℝ :=
  Complex.imCLM.comp (matrixBilinearCLM (Pi.single a 1) (Pi.single a 1))

theorem imDiagCLM_apply (a : Idx p n) (M : Matrix (Idx p n) (Idx p n) ℂ) :
    imDiagCLM a M = (M a a).im := by
  rw [entry_form M a a]; rfl

/-- `t ↦ m_n` as a bounded real-linear image of `J`. -/
noncomputable def mnCLM : Matrix (Idx p n) (Idx p n) ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.mul ℝ ℂ (ninv n)).comp (trCLM P1)

omit [DecidableEq n] in
theorem trace_P1_mul (M : Matrix (Idx p n) (Idx p n) ℂ) :
    Matrix.trace (P1 * M) = Matrix.trace (blk11 M) := by
  simp [Matrix.trace, Matrix.mul_apply, P1, Fintype.sum_sum_type, Matrix.one_apply]

theorem mnCLM_Jmat (Z : Matrix n p ℝ) : mnCLM (Jmat B A z Z) = mn B A z Z := by
  rw [mn, ← trace_P1_mul]; rfl

/-- A diagonal imaginary part is smooth along a real entry replacement line. -/
theorem im_J_line_contDiff (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ)
    (μ : n) (i : p) (a : Idx p n) (k : ℕ) :
    ContDiff ℝ k (fun t => (Jmat B A z (replaceRealEntry Z μ i t) a a).im) := by
  have h := (imDiagCLM a).contDiff.comp (J_contDiff hB hA hz Z μ i k)
  simpa only [Function.comp_def, imDiagCLM_apply] using h

theorem mn_line_contDiff (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ)
    (μ : n) (i : p) (k : ℕ) :
    ContDiff ℝ k (fun t => mn B A z (replaceRealEntry Z μ i t)) := by
  have h := (mnCLM (p := p) (n := n)).contDiff.comp (J_contDiff hB hA hz Z μ i k)
  simpa only [Function.comp_def, mnCLM_Jmat] using h

/-- At the current entry, the derivative of order `k` of a diagonal imaginary part is
bounded by `(k+1)!*(2*b)^k` times the largest of the three relevant diagonal imaginary parts. -/
theorem abs_iteratedDeriv_im_J_le (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ)
    (μ : n) (i : p) (a : Idx p n) {b : ℝ} (hb : ∀ x y, ‖Jmat B A z Z x y‖ ≤ b) (k : ℕ) :
    |iteratedDeriv k (fun t => (Jmat B A z (replaceRealEntry Z μ i t) a a).im) (Z μ i)| ≤
      (k + 1).factorial * (2 * b) ^ k * max (Jmat B A z Z a a).im
        (max (Jmat B A z Z (lab1 i) (lab1 i)).im (Jmat B A z Z (lab2 μ) (lab2 μ)).im) := by
  have h := iteratedDeriv_clm_J hB hA hz Z μ i (imDiagCLM a) k
  simp only [imDiagCLM_apply, map_smul] at h
  rw [h, ← Real.norm_eq_abs, norm_smul, norm_sign_factorial, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (abs_im_word_diag_le hB hA hz Z μ i a hb k)
    (Nat.cast_nonneg _)).trans (le_of_eq ?_)
  rw [Nat.factorial_succ]; push_cast; ring

/-- The trace of a word through its two outer factors. -/
theorem trace_P1_word (J : Matrix (Idx p n) (Idx p n) ℂ) (μ : n) (i : p) (m : ℕ) :
    Matrix.trace (P1 * (J * (Dmat μ i * J) ^ (m + 1))) =
      Matrix.trace (Dmat μ i * ((J * Dmat μ i) ^ m * (J * P1 * J))) := by
  have e : J * (Dmat μ i * J) ^ (m + 1) = J * (Dmat μ i * ((J * Dmat μ i) ^ m * J)) := by
    congr 1
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ih, pow_succ]; simp only [mul_assoc]
  rw [e, ← mul_assoc, Matrix.trace_mul_comm]
  simp only [mul_assoc]

/-- For `k = m+1`, the normalized trace derivative is bounded by
`k!*2*(2*b)^(k-1)` times the larger of the two relevant normalized diagonal imaginary parts. -/
theorem norm_iteratedDeriv_mn_succ_le (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im)
    (Z : Matrix n p ℝ) (μ : n) (i : p) {b : ℝ} (hb : ∀ x y, ‖Jmat B A z Z x y‖ ≤ b) (m : ℕ) :
    ‖iteratedDeriv (m + 1) (fun t => mn B A z (replaceRealEntry Z μ i t)) (Z μ i)‖ ≤
      (m + 1).factorial * (2 * (2 * b) ^ m) *
        max ((Jmat B A z Z (lab1 i) (lab1 i)).im / (Fintype.card n * z.im))
          ((Jmat B A z Z (lab2 μ) (lab2 μ)).im / (Fintype.card n * z.im)) := by
  have h := iteratedDeriv_clm_J hB hA hz Z μ i mnCLM (m + 1)
  simp only [mnCLM_Jmat, map_smul] at h
  set V := max (Jmat B A z Z (lab1 i) (lab1 i)).im (Jmat B A z Z (lab2 μ) (lab2 μ)).im with hV
  let T : Set (Idx p n) := {x | x = lab1 i ∨ x = lab2 μ}
  have hv0 := im_J_diag_nonneg hB hA hz Z
  have hT : ∀ x ∈ T, (Jmat B A z Z x x).im ≤ V := by
    rintro x (rfl | rfl)
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hV0 : 0 ≤ V := (hv0 _).trans (le_max_left _ _)
  have hM : ∀ x ∈ T, ∀ y ∈ T,
      ‖(Jmat B A z Z * P1 * Jmat B A z Z : Matrix (Idx p n) (Idx p n) ℂ) x y‖ ≤ V / z.im :=
    fun x hx y hy => (norm_J_P1_J_le hB hA hz Z Z x y).trans
      (div_le_div_of_nonneg_right (sqrt_mul_le_of_le (hv0 y) hV0 (hT x hx) (hT y hy)) hz.le)
  have hi : lab1 i ∈ T := Or.inl rfl
  have hμ : lab2 μ ∈ T := Or.inr rfl
  have hw := left_word_le hb hi hμ hM m
  have ht : ‖Matrix.trace (P1 * (Jmat B A z Z * (Dmat μ i * Jmat B A z Z) ^ (m + 1)))‖ ≤
      2 * ((2 * b) ^ m * (V / z.im)) := by
    rw [trace_P1_word, trace_Dmat_mul, two_mul]
    exact (norm_add_le _ _).trans (add_le_add (hw _ hμ _ hi) (hw _ hi _ hμ))
  have e : mnCLM (Jmat B A z Z * (Dmat μ i * Jmat B A z Z) ^ (m + 1)) =
      ninv n * Matrix.trace (P1 * (Jmat B A z Z * (Dmat μ i * Jmat B A z Z) ^ (m + 1))) := rfl
  rw [h, norm_smul, norm_sign_factorial, e, norm_mul, ninv_norm,
    max_div_div_right (by positivity : (0 : ℝ) ≤ Fintype.card n * z.im)]
  calc _ ≤ ((m + 1).factorial : ℝ) *
        ((Fintype.card n : ℝ)⁻¹ * (2 * ((2 * b) ^ m * (V / z.im)))) := by
        gcongr
    _ = _ := by rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring

end Deriv

end AnisotropicLocalLaws
