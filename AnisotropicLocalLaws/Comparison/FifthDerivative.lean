import AnisotropicLocalLaws.Comparison.EntryLine
import AnisotropicLocalLaws.Comparison.FifthDerivativeConstants

/-! # Fifth derivatives of resolvent moment observables

`Growth.normPow` gives derivative growth for even powers of a complex norm.
`cmpFifth_s` bounds the fifth derivative of a normalized diagonal moment.
`cmpFifth_Y` bounds the fifth derivative of an averaged error moment along one entry.
-/


open Finset
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

/-- `|f|^{2l}` for a complex `f` with the constants `cJ`. -/
theorem Growth.normPow {f : ℝ → ℂ} {t b N : ℝ} (h : Growth f t b N cJ) (l : ℕ) :
    Growth (fun r => ‖f r‖ ^ (2 * l)) t b (N ^ (2 * l)) (cPw l) := by
  have hc : Growth (fun r => starRingEnd ℂ (f r)) t b N cJ := by
    have h1 := h.clm (Complex.conjCLE : ℂ →L[ℝ] ℂ) (R := 1)
      (fun v => by rw [one_mul]; exact (RCLike.norm_conj v).le) zero_le_one
    rwa [one_mul] at h1
  have h0 := h.mul hc
  rw [cmpFifth_cmul_cJ] at h0
  have h2 := (h0.powD l).clm Complex.reCLM (R := 1)
    (fun v => by rw [one_mul]; exact Complex.abs_re_le_norm v) zero_le_one
  rw [one_mul, ← sq, ← pow_mul] at h2
  have e : (fun r => ‖f r‖ ^ (2 * l)) =
      fun r => Complex.reCLM ((f r * starRingEnd ℂ (f r)) ^ l) := by
    funext r
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow, Complex.reCLM_apply,
      Complex.ofReal_re, pow_mul]
  rw [e]
  exact h2

variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
variable {B : Matrix p p ℝ} {A : Matrix n n ℝ} {z : ℂ}

/-- Entry bounds and `8*χ*b ≤ 1` imply `4*|t - x|*b ≤ 1` for `|t|, |x| ≤ χ`. -/
theorem cmpFifth_small {x t χ b : ℝ} (hb : 0 ≤ b) (hx : |x| ≤ χ) (ht : |t| ≤ χ)
    (h : 8 * χ * b ≤ 1) : 4 * |t - x| * b ≤ 1 := by
  have h1 : |t - x| ≤ 2 * χ := (abs_sub t x).trans (by linarith)
  have h2 := mul_le_mul_of_nonneg_right h1 hb
  linarith

/-- `s_a(Z_r)^m` near `r = t`, in the form `Growth`, with sizes at `Z`. -/
theorem cmpFifth_growth_s (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ)
    (μ : n) (i : p) (a : Idx p n) {b t : ℝ} (hb : ∀ x y, ‖Jmat B A z Z x y‖ ≤ b)
    (h : 4 * |t - Z μ i| * b ≤ 1) (m : ℕ) :
    Growth (fun r => ((Jmat B A z (replaceRealEntry Z μ i r) a a).im /
        (Fintype.card n * z.im)) ^ m) t (2 * b)
      ((6 * ((Jmat B A z Z a a).im / (Fintype.card n * z.im) +
        (Jmat B A z Z (lab1 i) (lab1 i)).im / (Fintype.card n * z.im) +
        (Jmat B A z Z (lab2 μ) (lab2 μ)).im / (Fintype.card n * z.im))) ^ m) (cPw m) := by
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb a a)
  have hN : (0 : ℝ) ≤ Fintype.card n * z.im := mul_nonneg (Nat.cast_nonneg _) hz.le
  have p0 := fun M c => div_nonneg (cmpLine_im_nonneg hB hA hz M c) hN
  have h1 := growth_s_diag hB hA hz Z μ i a t (cmpLine_entry_le hB hA hz Z μ i t hb h)
  refine (h1.mono (by linarith) cImD_nonneg ?_ (fun _ => le_rfl) ?_).powD m
  · refine le_trans ?_ (cmpLine_size_le hB hA hz Z μ i t hb h a)
    have q1 := p0 (replaceRealEntry Z μ i t) a
    have q2 := p0 (replaceRealEntry Z μ i t) (lab1 i)
    have q3 := p0 (replaceRealEntry Z μ i t) (lab2 μ)
    exact max_le (by linarith) (max_le (by linarith) (by linarith))
  · have q1 := p0 Z a
    have q2 := p0 Z (lab1 i)
    have q3 := p0 Z (lab2 μ)
    linarith

/-- `|Y(Z_r)|^{2l}` near `r = t`, in the form `Growth`, with sizes at `Z`. -/
theorem cmpFifth_growth_Y (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ)
    (μ : n) (i : p) {b t : ℝ} (hb1 : 1 ≤ b) (hb : ∀ x y, ‖Jmat B A z Z x y‖ ≤ b)
    (h : 4 * |t - Z μ i| * b ≤ 1) (l : ℕ) :
    Growth (fun r => ‖mn B A z (replaceRealEntry Z μ i r) - mdet B A z‖ ^ (2 * l)) t (2 * b)
      ((6 * (‖mn B A z Z - mdet B A z‖ +
        (Jmat B A z Z (lab1 i) (lab1 i)).im / (Fintype.card n * z.im) +
        (Jmat B A z Z (lab2 μ) (lab2 μ)).im / (Fintype.card n * z.im))) ^ (2 * l))
      (cPw l) := by
  have hN : (0 : ℝ) ≤ Fintype.card n * z.im := mul_nonneg (Nat.cast_nonneg _) hz.le
  have p0 := fun M c => div_nonneg (cmpLine_im_nonneg hB hA hz M c) hN
  have h1 := growth_mn_sub hB hA hz Z μ i (mdet B A z) t (by linarith : 1 ≤ 2 * b)
    (cmpLine_entry_le hB hA hz Z μ i t hb h)
  refine (h1.mono (by linarith) cJ_nonneg ?_ (fun _ => le_rfl) ?_).normPow l
  · refine le_trans ?_ (cmpLine_Ysize_le hB hA hz Z μ i t hb1 hb h)
    rw [add_assoc]
    exact add_le_add le_rfl (max_le_add_of_nonneg (p0 _ _) (p0 _ _))
  · have q1 := norm_nonneg (mn B A z Z - mdet B A z)
    have q2 := p0 Z (lab1 i)
    have q3 := p0 Z (lab2 μ)
    linarith

section Main
variable (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) (s : n × p) {b χ : ℝ}
  (hb1 : 1 ≤ b) (hb : ∀ x y, ‖Jmat B A z Z x y‖ ≤ b) (hχ : 8 * χ * b ≤ 1)
  (hq : |Z s.1 s.2| ≤ χ)
include hB hA hz hb1 hb hχ hq

omit hb1 in
/-- The fifth derivative of the normalized diagonal moment is bounded by `cFifthS l*b^5`
times the original three-diagonal scale to the power `2*l`, throughout `[-χ, χ]`. -/
theorem cmpFifth_s (a : Idx p n) (l : ℕ) : ∀ t, |t| ≤ χ →
    |iteratedDeriv 5 (fun r => ((Jmat B A z (replaceRealEntry Z s.1 s.2 r) a a).im /
        (Fintype.card n * z.im)) ^ (2 * l)) t| ≤
      cFifthS l * b ^ 5 * ((Jmat B A z Z a a).im / (Fintype.card n * z.im) +
        (Jmat B A z Z (lab1 s.2) (lab1 s.2)).im / (Fintype.card n * z.im) +
        (Jmat B A z Z (lab2 s.1) (lab2 s.1)).im / (Fintype.card n * z.im)) ^ (2 * l) := by
  intro t ht
  have h := (cmpFifth_growth_s hB hA hz Z s.1 s.2 a hb
    (cmpFifth_small ((norm_nonneg _).trans (hb a a)) hq ht hχ) (2 * l)).2 5
  rwa [cFifthS_eq, Real.norm_eq_abs] at h

/-- The fifth derivative of the averaged error moment is bounded by `cFifthY l*b^5`
times the original error and two-diagonal scale to the power `2*l`, throughout `[-χ, χ]`. -/
theorem cmpFifth_Y (l : ℕ) : ∀ t, |t| ≤ χ →
    |iteratedDeriv 5 (fun r =>
        ‖mn B A z (replaceRealEntry Z s.1 s.2 r) - mdet B A z‖ ^ (2 * l)) t| ≤
      cFifthY l * b ^ 5 * (‖mn B A z Z - mdet B A z‖ +
        (Jmat B A z Z (lab1 s.2) (lab1 s.2)).im / (Fintype.card n * z.im) +
        (Jmat B A z Z (lab2 s.1) (lab2 s.1)).im / (Fintype.card n * z.im)) ^ (2 * l) := by
  intro t ht
  have h := (cmpFifth_growth_Y hB hA hz Z s.1 s.2 hb1 hb
    (cmpFifth_small (by linarith) hq ht hχ) l).2 5
  rwa [cFifthY_eq, Real.norm_eq_abs] at h

end Main

end AnisotropicLocalLaws
