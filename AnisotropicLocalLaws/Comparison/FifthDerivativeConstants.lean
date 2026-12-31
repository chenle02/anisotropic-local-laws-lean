import AnisotropicLocalLaws.Comparison.DerivativesOnLine

/-! # Constants for derivative bounds of powers

`cPw` defines derivative constants for powers by the Leibniz convolution.
`cmpFifth_cPw` evaluates them through derivative order five.
`cFifthS` and `cFifthY` collect the constants for the two resolvent moment observables.
-/


open Finset
open scoped Nat

namespace AnisotropicLocalLaws

/-- The product of the constants `cJ` with themselves is `cImD`. -/
theorem cmpFifth_cmul_cJ : cmul cJ cJ = cImD := by
  funext k
  have h : ∀ j ∈ range (k + 1), (k.choose j : ℝ) * (cJ j * cJ (k - j)) = (k ! : ℝ) * 2 ^ k := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have e1 : (k.choose j : ℝ) * j ! * (k - j)! = k ! := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
    have e2 : (2 : ℝ) ^ j * 2 ^ (k - j) = 2 ^ k := by rw [← pow_add, Nat.add_sub_cancel' hjk]
    rw [cJ, cJ, ← e1, ← e2]; ring
  rw [cmul, sum_congr rfl h, sum_const, card_range, nsmul_eq_mul, cImD, Nat.factorial_succ]
  push_cast
  ring

/-- The constants of an `m`-th power of a function with the constants `cImD`. -/
def cPw : ℕ → ℕ → ℝ
  | 0 => fun k => if k = 0 then 1 else 0
  | m + 1 => cmul (cPw m) cImD

theorem cPw_nonneg (m k : ℕ) : 0 ≤ cPw m k := by
  induction m generalizing k with
  | zero => simp only [cPw]; split_ifs <;> norm_num
  | succ m ih => exact cmul_nonneg ih cImD_nonneg k

/-- Powers of a function with the constants `cImD`; no lower bound for `b`. -/
theorem Growth.powD {E : Type*} [NormedRing E] [NormOneClass E] [NormedAlgebra ℝ E] {f : ℝ → E}
    {t b N : ℝ} (h : Growth f t b N cImD) (m : ℕ) :
    Growth (fun r => f r ^ m) t b (N ^ m) (cPw m) := by
  induction m with
  | zero =>
    simp only [pow_zero]
    refine ⟨fun k => contDiff_const, fun k => ?_⟩
    rw [iteratedDeriv_const, cPw]
    split_ifs with h
    · subst h; simp
    · simp [h]
  | succ m ih =>
    simp only [pow_succ]
    exact ih.mul h

/-- `cPw m k = 2^k · 2m (2m+1) ⋯ (2m+k-1)` for `k ≤ 5`. -/
theorem cmpFifth_cPw (m : ℕ) :
    cPw m 0 = 1 ∧ cPw m 1 = 2 * (2 * m) ∧
    cPw m 2 = 4 * (2 * m * (2 * m + 1)) ∧
    cPw m 3 = 8 * (2 * m * (2 * m + 1) * (2 * m + 2)) ∧
    cPw m 4 = 16 * (2 * m * (2 * m + 1) * (2 * m + 2) * (2 * m + 3)) ∧
    cPw m 5 = 32 * (2 * m * (2 * m + 1) * (2 * m + 2) * (2 * m + 3) * (2 * m + 4)) := by
  have c0 : cImD 0 = 1 := by norm_num [cImD, Nat.factorial]
  have c1 : cImD 1 = 4 := by norm_num [cImD, Nat.factorial]
  have c2 : cImD 2 = 24 := by norm_num [cImD, Nat.factorial]
  have c3 : cImD 3 = 192 := by norm_num [cImD, Nat.factorial]
  have c4 : cImD 4 = 1920 := by norm_num [cImD, Nat.factorial]
  have c5 : cImD 5 = 23040 := by norm_num [cImD, Nat.factorial]
  have b42 : Nat.choose 4 2 = 6 := rfl
  have b52 : Nat.choose 5 2 = 10 := rfl
  have b53 : Nat.choose 5 3 = 10 := rfl
  have b32 : Nat.choose 3 2 = 3 := rfl
  have b43 : Nat.choose 4 3 = 4 := rfl
  have b54 : Nat.choose 5 4 = 5 := rfl
  induction m with
  | zero => simp [cPw]
  | succ m ih =>
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [cPw, cmul, sum_range_succ, sum_range_zero, h0, h1, h2, h3, h4, h5, c0, c1, c2,
        c3, c4, c5, b42, b52, b53, b32, b43, b54, Nat.choose_zero_right, Nat.choose_one_right,
        Nat.choose_self, Nat.sub_self, Nat.sub_zero, Nat.reduceSub, Nat.reduceAdd] <;>
      push_cast <;> ring

/-- The fifth derivative coefficient for a normalized diagonal moment. -/
def cFifthS (l : ℕ) : ℝ :=
  1024 * 36 ^ l * (4 * l * (4 * l + 1) * (4 * l + 2) * (4 * l + 3) * (4 * l + 4))

/-- The fifth derivative coefficient for an averaged error moment. -/
def cFifthY (l : ℕ) : ℝ :=
  1024 * 36 ^ l * (2 * l * (2 * l + 1) * (2 * l + 2) * (2 * l + 3) * (2 * l + 4))

theorem cFifthS_nonneg (l : ℕ) : 0 ≤ cFifthS l := by unfold cFifthS; positivity

theorem cFifthY_nonneg (l : ℕ) : 0 ≤ cFifthY l := by unfold cFifthY; positivity

theorem cFifthS_eq (l : ℕ) (b x : ℝ) :
    cPw (2 * l) 5 * (2 * b) ^ 5 * (6 * x) ^ (2 * l) = cFifthS l * b ^ 5 * x ^ (2 * l) := by
  rw [(cmpFifth_cPw (2 * l)).2.2.2.2.2, cFifthS, mul_pow 6 x, pow_mul 6 2 l]
  push_cast
  norm_num
  ring

theorem cFifthY_eq (l : ℕ) (b x : ℝ) :
    cPw l 5 * (2 * b) ^ 5 * (6 * x) ^ (2 * l) = cFifthY l * b ^ 5 * x ^ (2 * l) := by
  rw [(cmpFifth_cPw l).2.2.2.2.2, cFifthY, mul_pow 6 x, pow_mul 6 2 l]
  norm_num
  ring

end AnisotropicLocalLaws
