import AnisotropicLocalLaws.Component.BulkBounds
import AnisotropicLocalLaws.Dyson.LipschitzTransform

/-! # Hilbert-Schmidt estimates for the stability determinant

`hs2_twist` expresses a phase-twisted Hilbert-Schmidt norm through a trace.
`phase_align` controls the real parts of two nearly reciprocal complex numbers.
`AR_identities` gives resolvent identities, and `alpha_beta_facts` bounds the scalar factors
in the stability determinant for a solution of the scalar system.
-/

open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section HS
variable {ι : Type*} [Fintype ι]

theorem hs2_eq_re_trace (X : Matrix ι ι ℂ) : hs2 X = (Matrix.trace (X * Xᴴ)).re := by
  rw [trace_mul_conjTranspose_eq, Complex.ofReal_re]

theorem hs2_conjTranspose (X : Matrix ι ι ℂ) : hs2 Xᴴ = hs2 X := by
  simp only [hs2, Matrix.conjTranspose_apply, norm_star]
  exact Finset.sum_comm

theorem hs2_smul (a : ℂ) (X : Matrix ι ι ℂ) : hs2 (a • X) = ‖a‖ ^ 2 * hs2 X := by
  simp only [hs2, Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

theorem hs2_add_le (X Y : Matrix ι ι ℂ) : hs2 (X + Y) ≤ 2 * hs2 X + 2 * hs2 Y := by
  simp only [hs2, Finset.mul_sum, ← Finset.sum_add_distrib, Matrix.add_apply]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (X i j) (Y i j)) 2
  nlinarith [sq_nonneg (‖X i j‖ - ‖Y i j‖)]

/-- `‖LX‖_{HS} ≤ ‖L‖ ‖X‖_{HS}`. -/
theorem hs2_mul_le [DecidableEq ι] (L X : Matrix ι ι ℂ) : hs2 (L * X) ≤ ‖L‖ ^ 2 * hs2 X := by
  have h1 : ∀ b : ι, ∑ a, ‖(L * X) a b‖ ^ 2 ≤ ‖L‖ ^ 2 * ∑ a, ‖X a b‖ ^ 2 := by
    intro b
    have h2 := vectorEnergy_mulVec_le L (X *ᵥ Pi.single b 1) ‖L‖ (norm_nonneg _) le_rfl
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at h2
    exact h2
  calc hs2 (L * X) = ∑ b, ∑ a, ‖(L * X) a b‖ ^ 2 := by rw [hs2, Finset.sum_comm]
    _ ≤ ∑ b, ‖L‖ ^ 2 * ∑ a, ‖X a b‖ ^ 2 := Finset.sum_le_sum fun b _ => h1 b
    _ = _ := by rw [← Finset.mul_sum, hs2, Finset.sum_comm]

/-- For `|e| = 1`: `‖ēX - eX*‖²_{HS} = 2‖X‖²_{HS} - 2 Re(ē² Tr X²)`. -/
theorem hs2_twist (X : Matrix ι ι ℂ) {e : ℂ} (he : star e * e = 1) :
    hs2 (star e • X - e • Xᴴ) = 2 * hs2 X - 2 * (star e ^ 2 * Matrix.trace (X * X)).re := by
  have h1 : (star e • X - e • Xᴴ) * (star e • X - e • Xᴴ)ᴴ =
      X * Xᴴ + Xᴴ * X - (star e ^ 2) • (X * X) - (star e ^ 2 • (X * X))ᴴ := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, star_star, star_pow, sub_mul, mul_sub, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul]
    rw [he, mul_comm e (star e), he, one_smul, one_smul, ← sq, ← sq]
    abel
  rw [hs2_eq_re_trace, h1, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add,
    Matrix.trace_conjTranspose, Matrix.trace_smul, Matrix.trace_mul_comm Xᴴ X,
    trace_mul_conjTranspose_eq, smul_eq_mul]
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.star_def, Complex.conj_re]
  ring

end HS

/-- Every complex `s` is `|s| e²` with `|e| = 1`. -/
theorem exists_half_phase (s : ℂ) : ∃ e : ℂ, star e * e = 1 ∧ s = (‖s‖ : ℂ) * e ^ 2 := by
  refine ⟨Complex.exp ((s.arg / 2 : ℝ) * Complex.I), ?_, ?_⟩
  · rw [Complex.star_def, mul_comm, Complex.mul_conj', Complex.norm_exp_ofReal_mul_I]
    norm_num
  · rw [← Complex.exp_nat_mul]
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I s]
    congr 2
    push_cast
    ring

/-- The scalar step: if `|1 - S₁S₂| ≤ ε`, `S₁ = |S₁|e²`, `|S₁| ≤ α`, `|S₂| ≤ β`, `αβ ≤ 1` and
`ε < 1`, then `Re(ē²S₁) ≥ (1 - ε)α` and `Re(e²S₂) ≥ (1 - ε)β`. -/
theorem phase_align {S₁ S₂ e : ℂ} {α β ε : ℝ} (he : star e * e = 1) (hS : S₁ = (‖S₁‖ : ℂ) * e ^ 2)
    (h1 : ‖S₁‖ ≤ α) (h2 : ‖S₂‖ ≤ β) (hab : α * β ≤ 1) (hε : ‖1 - S₁ * S₂‖ ≤ ε) (hε1 : ε < 1) :
    (1 - ε) * α ≤ (star e ^ 2 * S₁).re ∧ (1 - ε) * β ≤ (e ^ 2 * S₂).re := by
  have hα : 0 ≤ α := (norm_nonneg _).trans h1
  have hβ : 0 ≤ β := (norm_nonneg _).trans h2
  have hne : ‖e ^ 2‖ = 1 := by
    have h := congrArg norm he
    rw [norm_mul, norm_star, norm_one] at h
    rw [norm_pow, sq]; exact h
  have e1 : (star e ^ 2 * S₁).re = ‖S₁‖ := by
    have : star e ^ 2 * S₁ = (‖S₁‖ : ℂ) := by
      calc star e ^ 2 * S₁ = star e ^ 2 * ((‖S₁‖ : ℂ) * e ^ 2) := by rw [← hS]
        _ = (‖S₁‖ : ℂ) * (star e * e) ^ 2 := by ring
        _ = _ := by rw [he, one_pow, mul_one]
    rw [this, Complex.ofReal_re]
  set r := (e ^ 2 * S₂).re with hr
  have e2 : (S₁ * S₂).re = ‖S₁‖ * r := by
    have : S₁ * S₂ = (‖S₁‖ : ℂ) * (e ^ 2 * S₂) := by
      calc S₁ * S₂ = ((‖S₁‖ : ℂ) * e ^ 2) * S₂ := by rw [← hS]
        _ = _ := by ring
    rw [this, Complex.re_ofReal_mul]
  have hrβ : r ≤ β := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, hne, one_mul]; exact h2
  have h3 : 1 - ε ≤ ‖S₁‖ * r := by
    have := (Complex.re_le_norm (1 - S₁ * S₂)).trans hε
    rw [Complex.sub_re, Complex.one_re, e2] at this
    linarith
  have hs0 := norm_nonneg S₁
  have hr0 : 0 < r := by
    by_contra h
    nlinarith [mul_nonneg hs0 (neg_nonneg.mpr (not_lt.mp h))]
  have hβ0 : 0 < β := hr0.trans_le hrβ
  have hα0 : 0 < α := by
    refine lt_of_lt_of_le ?_ h1
    by_contra h
    have : ‖S₁‖ = 0 := le_antisymm (not_lt.mp h) hs0
    rw [this, zero_mul] at h3
    linarith
  rw [e1]
  constructor
  · refine le_of_mul_le_mul_right ?_ hβ0
    calc (1 - ε) * α * β = (1 - ε) * (α * β) := by ring
      _ ≤ (1 - ε) * 1 := mul_le_mul_of_nonneg_left hab (by linarith)
      _ ≤ ‖S₁‖ * r := by linarith
      _ ≤ ‖S₁‖ * β := mul_le_mul_of_nonneg_left hrβ hs0
  · refine le_of_mul_le_mul_left ?_ hα0
    calc α * ((1 - ε) * β) = (1 - ε) * (α * β) := by ring
      _ ≤ (1 - ε) * 1 := mul_le_mul_of_nonneg_left hab (by linarith)
      _ ≤ ‖S₁‖ * r := by linarith
      _ ≤ α * r := mul_le_mul_of_nonneg_right h1 hr0.le

section Bound
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ}

/-- `mY - m̄Y* = (m - m̄) R*Y` and `Y = (1 + m̄A) R*Y`, for `Y = AR`, `R = (1 + mA)⁻¹`. -/
theorem AR_identities (hA : Aᵀ = A) {m : ℂ} (hR : IsUnit (1 + m • cx A)) :
    m • (cx A * Rof A m) - star m • (cx A * Rof A m)ᴴ =
        (m - star m) • ((Rof A m)ᴴ * (cx A * Rof A m)) ∧
      cx A * Rof A m = (1 + star m • cx A) * ((Rof A m)ᴴ * (cx A * Rof A m)) := by
  set R := Rof A m
  have hAH : (cx A)ᴴ = cx A := real_symmetric_matrix_hermitian A hA
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hR
  have h1 : (1 + m • cx A) * R = 1 := Matrix.mul_nonsing_inv _ hdet
  have h1' : R * (1 + m • cx A) = 1 := Matrix.nonsing_inv_mul _ hdet
  have hNH : (1 + m • cx A)ᴴ = 1 + star m • cx A := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hAH]
  have h2 : Rᴴ * (1 + star m • cx A) = 1 := by
    rw [← hNH, ← Matrix.conjTranspose_mul, h1, Matrix.conjTranspose_one]
  have h3 : (1 + star m • cx A) * Rᴴ = 1 := by
    rw [← hNH, ← Matrix.conjTranspose_mul, h1', Matrix.conjTranspose_one]
  constructor
  · have a1 : m • (cx A * R) = 1 - R := by
      rw [eq_sub_iff_add_eq, ← Matrix.smul_mul]
      calc m • cx A * R + R = (1 + m • cx A) * R := by rw [add_mul, one_mul, add_comm]
        _ = 1 := h1
    have a2 : star m • (cx A * R)ᴴ = 1 - Rᴴ := by
      rw [← Matrix.conjTranspose_smul, a1, Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
    rw [a1, a2]
    calc 1 - R - (1 - Rᴴ) = Rᴴ * ((1 + m • cx A) * R) - Rᴴ * (1 + star m • cx A) * R := by
          rw [h1, h2, mul_one, one_mul]; abel
      _ = Rᴴ * ((m - star m) • cx A) * R := by
          rw [← mul_assoc, ← sub_mul, ← mul_sub, add_sub_add_left_eq_sub, ← sub_smul]
      _ = _ := by rw [Matrix.mul_smul, Matrix.smul_mul, mul_assoc]
  · rw [← mul_assoc, h3, one_mul]

/-- `|m|² ≤ y α`, `α = n⁻¹‖M‖²_{HS}`, `y = p/n`. -/
theorem norm_m_sq_le {w m : ℂ} (hsol : m = ninv n * Matrix.trace (Mof B w (phi A m))) :
    ‖m‖ ^ 2 ≤ (Fintype.card p : ℝ) / Fintype.card n * alphaOf B A w m := by
  have h := norm_trace_sq_le_card (Mof B w (phi A m))
  have e : ‖m‖ = (Fintype.card n : ℝ)⁻¹ * ‖Matrix.trace (Mof B w (phi A m))‖ := by
    conv_lhs => rw [hsol, norm_mul, ninv, norm_inv, Complex.norm_natCast]
  rw [e, mul_pow, alphaOf]
  calc _ ≤ ((Fintype.card n : ℝ)⁻¹) ^ 2 * (Fintype.card p * hs2 (Mof B w (phi A m))) :=
        mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by ring

/-- For a solution of the scalar system, `Im m = α Im h`, `αβ ≤ 1`, `|S₁| ≤ α`
and `|S₂| ≤ β`. -/
theorem alpha_beta_facts (hB : Bᵀ = B) (hA : Aᵀ = A) {w m : ℂ} (hw : 0 < w.im) (hm : 0 < m.im)
    (hsol : m = ninv n * Matrix.trace (Mof B w (phi A m)))
    (hR : IsUnit (1 + m • cx A)) (hM : IsUnit (cx B + (phi A m - w) • (1 : Matrix p p ℂ))) :
    m.im = (w - phi A m).im * alphaOf B A w m ∧ alphaOf B A w m * betaOf A m ≤ 1 ∧
      ‖Sfac1 B A w m m‖ ≤ alphaOf B A w m ∧ ‖Sfac2 A m m‖ ≤ betaOf A m := by
  have hn := ninv_eq_real n
  have hc : 0 ≤ (Fintype.card n : ℝ)⁻¹ := by positivity
  have hIm : m.im = (w - phi A m).im * alphaOf B A w m := by
    have := congrArg Complex.im hsol
    rw [hn, Complex.im_ofReal_mul, im_trace_Mof hB hM] at this
    rw [this, alphaOf]; ring
  have hIh : (w - phi A m).im = w.im + m.im * betaOf A m := by
    have hφ : (phi A m).im = (Fintype.card n : ℝ)⁻¹ * (-m.im * hs2 (cx A * Rof A m)) := by
      rw [phi, hn, Complex.im_ofReal_mul, im_trace_ARof hA hR]
    rw [Complex.sub_im, hφ, betaOf]; ring
  have hβ := betaOf_nonneg A m
  have hh : 0 < (w - phi A m).im := by rw [hIh]; nlinarith
  refine ⟨hIm, ?_, ?_, ?_⟩
  · refine le_of_mul_le_mul_left ?_ hh
    calc (w - phi A m).im * (alphaOf B A w m * betaOf A m)
        = (w - phi A m).im * alphaOf B A w m * betaOf A m := by ring
      _ = m.im * betaOf A m := by rw [← hIm]
      _ ≤ (w - phi A m).im * 1 := by rw [mul_one]; linarith
  · rw [Sfac1, norm_mul, hn, Complex.norm_real, Real.norm_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (norm_trace_sq_le _) hc
  · have e : cx A * Rof A m * cx A * Rof A m = (cx A * Rof A m) * (cx A * Rof A m) := by
      simp only [mul_assoc]
    rw [Sfac2, e, norm_mul, hn, Complex.norm_real, Real.norm_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (norm_trace_sq_le _) hc

end Bound

end AnisotropicLocalLaws
