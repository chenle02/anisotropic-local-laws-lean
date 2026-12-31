import AnisotropicLocalLaws.Comparison.FifthDerivativeCrude

/-! # Fifth derivative bounds with an exceptional-event term

`cmpFifth_s_all` bounds fifth derivatives of normalized diagonal moments.
`cmpFifth_Y_all` bounds fifth derivatives of averaged error moments.
Each bound includes a polynomial error when the resolvent entry bound fails.
-/


open Finset
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
variable {B : Matrix p p ℝ} {A : Matrix n n ℝ} {z : ℂ}

section All
variable (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) {K : ℝ} (hK : 1 ≤ K)
  (hN : (1 : ℝ) ≤ Fintype.card n) (hη : (Fintype.card n : ℝ)⁻¹ ≤ z.im)
  (hAK : ‖A.map Complex.ofReal‖ ≤ K) (hp : (Fintype.card p : ℝ) ≤ K * Fintype.card n)
  (Z : Matrix n p ℝ) (hZ : ∀ a b, |Z a b| ≤ 1) (s : n × p) {β χ : ℝ} (hβ : 1 ≤ β)
  (hχ : 8 * χ * β ≤ 1) (hq : |Z s.1 s.2| ≤ χ)
include hB hA hz hK hN hη hAK hp hZ hβ hχ hq

open Classical in
/-- A fifth derivative bound for the diagonal moment, with a polynomial term when
the resolvent entry bound fails. -/
theorem cmpFifth_s_all (a : Idx p n) (l : ℕ) : ∀ t, |t| ≤ χ →
    |iteratedDeriv 5 (fun r => ((Jmat B A z (replaceRealEntry Z s.1 s.2 r) a a).im /
        (Fintype.card n * z.im)) ^ (2 * l)) t| ≤
      cFifthS l * β ^ 5 * ((Jmat B A z Z a a).im / (Fintype.card n * z.im) +
        (Jmat B A z Z (lab1 s.2) (lab1 s.2)).im / (Fintype.card n * z.im) +
        (Jmat B A z Z (lab2 s.1) (lab2 s.1)).im / (Fintype.card n * z.im)) ^ (2 * l) +
      if ∀ x y, ‖Jmat B A z Z x y‖ ≤ β then 0 else
        cCrude K l * (Fintype.card n : ℝ) ^ (10 * l + 25) := by
  intro t ht
  split_ifs with h
  · rw [add_zero]
    exact cmpFifth_s hB hA hz Z s h hχ hq a l t ht
  · have hχ0 : 0 ≤ χ := (abs_nonneg _).trans hq
    have ht1 : |t| ≤ 1 := by nlinarith
    have h1 := (cmpFifth_crude hB hA hz hK hN hη hAK hp Z hZ s l le_rfl t ht1).1 a
    have h2 : 0 ≤ cFifthS l * β ^ 5 * ((Jmat B A z Z a a).im / (Fintype.card n * z.im) +
        (Jmat B A z Z (lab1 s.2) (lab1 s.2)).im / (Fintype.card n * z.im) +
        (Jmat B A z Z (lab2 s.1) (lab2 s.1)).im / (Fintype.card n * z.im)) ^ (2 * l) :=
      mul_nonneg (mul_nonneg (cFifthS_nonneg l) (by positivity)) ((even_two_mul l).pow_nonneg _)
    linarith

open Classical in
/-- A fifth derivative bound for the averaged error moment, with a polynomial term when
the resolvent entry bound fails. -/
theorem cmpFifth_Y_all (l : ℕ) : ∀ t, |t| ≤ χ →
    |iteratedDeriv 5 (fun r =>
        ‖mn B A z (replaceRealEntry Z s.1 s.2 r) - mdet B A z‖ ^ (2 * l)) t| ≤
      cFifthY l * β ^ 5 * (‖mn B A z Z - mdet B A z‖ +
        (Jmat B A z Z (lab1 s.2) (lab1 s.2)).im / (Fintype.card n * z.im) +
        (Jmat B A z Z (lab2 s.1) (lab2 s.1)).im / (Fintype.card n * z.im)) ^ (2 * l) +
      if ∀ x y, ‖Jmat B A z Z x y‖ ≤ β then 0 else
        cCrude K l * (Fintype.card n : ℝ) ^ (10 * l + 25) := by
  intro t ht
  split_ifs with h
  · rw [add_zero]
    exact cmpFifth_Y hB hA hz Z s hβ h hχ hq l t ht
  · have hχ0 : 0 ≤ χ := (abs_nonneg _).trans hq
    have ht1 : |t| ≤ 1 := by nlinarith
    have h1 := (cmpFifth_crude hB hA hz hK hN hη hAK hp Z hZ s l le_rfl t ht1).2
    have h2 : 0 ≤ cFifthY l * β ^ 5 * (‖mn B A z Z - mdet B A z‖ +
        (Jmat B A z Z (lab1 s.2) (lab1 s.2)).im / (Fintype.card n * z.im) +
        (Jmat B A z Z (lab2 s.1) (lab2 s.1)).im / (Fintype.card n * z.im)) ^ (2 * l) :=
      mul_nonneg (mul_nonneg (cFifthY_nonneg l) (by positivity)) ((even_two_mul l).pow_nonneg _)
    linarith

end All

end AnisotropicLocalLaws
