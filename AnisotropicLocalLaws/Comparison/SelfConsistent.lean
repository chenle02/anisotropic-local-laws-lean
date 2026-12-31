import Mathlib

/-! # Closing estimates for finite replacement families

`steps_le` sums bounds for adding single elements to a finite set.
`close_famMax` bounds a family maximum using small replacement costs and its initial maximum.
`theta_card_small` proves the required smallness for a polynomially decaying entry bound.
-/


open Filter Finset
open scoped Topology

namespace AnisotropicLocalLaws

section Close
variable {σ L : Type*} [DecidableEq σ]

/-- The sum of the steps: `f l S ≤ f l ∅ + |S| d`. -/
theorem steps_le {f : Finset σ → ℝ} {d : ℝ} (hstep : ∀ S, ∀ q ∉ S, f (insert q S) ≤ f S + d)
    (S : Finset σ) : f S ≤ f ∅ + #S * d := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert q S hq ih =>
    rw [card_insert_of_notMem hq, Nat.cast_add, Nat.cast_one]
    linarith [hstep S q hq]

variable [Fintype σ]

/-- **Closing the estimate**, with any bound `m0` of the values at `∅`, and one-sided steps. The
index set `L` is arbitrary; `M` is a bound of all values and is attained. -/
theorem close_of_attained {f : L → Finset σ → ℝ} {e θ M m0 : ℝ} (hf : ∀ l S, 0 ≤ f l S)
    (he : 0 ≤ e) (hθ : 0 ≤ θ) (hθσ : θ * Fintype.card σ ≤ 1 / 2) (hM : ∀ l S, f l S ≤ M)
    (hatt : ∃ l S, f l S = M) (h0 : ∀ l, f l ∅ ≤ m0)
    (hstep : ∀ l S, ∀ q ∉ S, f l (insert q S) ≤ f l S + θ * (M + e)) (l : L) (S : Finset σ) :
    f l S ≤ 2 * m0 + e := by
  obtain ⟨l1, S1, h1⟩ := hatt
  have hMe : 0 ≤ M + e := add_nonneg (h1 ▸ hf l1 S1) he
  have hc : (#S1 : ℝ) * (θ * (M + e)) ≤ 1 / 2 * (M + e) := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ hθσ) hMe
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_univ S1) hθ
  linarith [steps_le (hstep l1) S1, h0 l1, hM l S]

variable [Fintype L] [Nonempty L]

/-- Small absolute replacement costs bound every family value by twice the initial
maximum plus the error term. -/
theorem close_max {f : L → Finset σ → ℝ} {e θ M : ℝ} (hf : ∀ l S, 0 ≤ f l S)
    (he : 0 ≤ e) (hθ : 0 ≤ θ) (hθσ : θ * Fintype.card σ ≤ 1 / 2) (hM : ∀ l S, f l S ≤ M)
    (hatt : ∃ l S, f l S = M)
    (hstep : ∀ l S, ∀ q ∉ S, |f l (insert q S) - f l S| ≤ θ * (M + e)) (l : L) (S : Finset σ) :
    f l S ≤ 2 * univ.sup' univ_nonempty (fun l' => f l' ∅) + e :=
  close_of_attained hf he hθ hθσ hM hatt
    (fun l' => le_sup' (fun l' => f l' ∅) (mem_univ l'))
    (fun l S q hq => by linarith [le_abs_self (f l (insert q S) - f l S), hstep l S q hq]) l S

/-- The largest value of `f` over all labels and all subsets. -/
noncomputable def famMax (f : L → Finset σ → ℝ) : ℝ :=
  univ.sup' univ_nonempty fun x : L × Finset σ => f x.1 x.2

omit [DecidableEq σ] in
theorem le_famMax (f : L → Finset σ → ℝ) (l : L) (S : Finset σ) : f l S ≤ famMax f :=
  le_sup' (fun x : L × Finset σ => f x.1 x.2) (mem_univ (l, S))

omit [DecidableEq σ] in
theorem famMax_attained (f : L → Finset σ → ℝ) : ∃ l S, f l S = famMax f := by
  obtain ⟨x, -, hx⟩ := exists_mem_eq_sup' univ_nonempty fun x : L × Finset σ => f x.1 x.2
  exact ⟨x.1, x.2, hx.symm⟩

omit [DecidableEq σ] in
theorem famMax_le {f : L → Finset σ → ℝ} {c : ℝ} (h : ∀ l S, f l S ≤ c) : famMax f ≤ c :=
  sup'_le _ _ fun x _ => h x.1 x.2

/-- **Closing the estimate, with the supremum**: `M` is the maximum of the finite family, so the
user gives no maximizer. The conclusion bounds the maximum itself. -/
theorem close_famMax {f : L → Finset σ → ℝ} {e θ : ℝ} (hf : ∀ l S, 0 ≤ f l S)
    (he : 0 ≤ e) (hθ : 0 ≤ θ) (hθσ : θ * Fintype.card σ ≤ 1 / 2)
    (hstep : ∀ l S, ∀ q ∉ S, |f l (insert q S) - f l S| ≤ θ * (famMax f + e)) :
    famMax f ≤ 2 * univ.sup' univ_nonempty (fun l' => f l' ∅) + e :=
  famMax_le (close_max hf he hθ hθσ (le_famMax f) (famMax_attained f) hstep)

end Close

/-! ### Small total replacement cost -/

/-- For `0 ≤ x ≤ K n^{-c}` and `ε ≤ c/10`: `C n^{5ε} x ≤ 1/2` for `n` large, uniformly in `x`. -/
theorem level_small_unif {c ε : ℝ} (hc : 0 < c) (hε : ε ≤ c / 10) (C K : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, 0 ≤ x → x ≤ K * (n : ℝ) ^ (-c) →
      C * (n : ℝ) ^ (5 * ε) * x ≤ 1 / 2 := by
  have h1 : Tendsto (fun n : ℕ => |C| * K * (n : ℝ) ^ (-(c / 2))) atTop (𝓝 (|C| * K * 0)) :=
    ((tendsto_rpow_neg_atTop (half_pos hc)).comp tendsto_natCast_atTop_atTop).const_mul _
  rw [mul_zero] at h1
  filter_upwards [h1.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    eventually_ge_atTop 1] with n hn hn1 x hx0 hx
  have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  have hK : 0 ≤ K * (n : ℝ) ^ (-c) := hx0.trans hx
  calc C * (n : ℝ) ^ (5 * ε) * x
      ≤ |C| * (n : ℝ) ^ (c / 2) * (K * (n : ℝ) ^ (-c)) := by
        refine mul_le_mul (mul_le_mul (le_abs_self C)
          (Real.rpow_le_rpow_of_exponent_le h1n (by linarith)) (by positivity) (abs_nonneg C))
          hx hx0 (by positivity)
    _ = |C| * K * (n : ℝ) ^ (-(c / 2)) := by
        have e : (n : ℝ) ^ (-(c / 2)) = (n : ℝ) ^ (c / 2) * (n : ℝ) ^ (-c) := by
          rw [← Real.rpow_add hn0]; congr 1; ring
        rw [e]; ring
    _ ≤ 1 / 2 := hn

/-- The hypothesis `θ |σ| ≤ 1/2` of `close_famMax` for `θ = C n^{5ε} x n⁻²` and the `n p` entries,
`p ≤ K n`, uniformly in the level `x` and in `p`. -/
theorem theta_card_small {c ε C K K1 : ℝ} (hc : 0 < c) (hε : ε ≤ c / 10) (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ (x : ℝ) (p : ℕ), 0 ≤ x → x ≤ K1 * (n : ℝ) ^ (-c) → (p : ℝ) ≤ K * n →
      C * (n : ℝ) ^ (5 * ε) * x * ((n : ℝ) ^ 2)⁻¹ * Fintype.card (Fin n × Fin p) ≤ 1 / 2 := by
  filter_upwards [level_small_unif hc hε (C * K) K1, eventually_ge_atTop 1] with n hn hn1 x p h0 hx hp
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  refine le_trans ?_ (hn x h0 hx)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]
  calc C * (n : ℝ) ^ (5 * ε) * x * ((n : ℝ) ^ 2)⁻¹ * (n * p)
      ≤ C * (n : ℝ) ^ (5 * ε) * x * ((n : ℝ) ^ 2)⁻¹ * (n * (K * n)) := by gcongr
    _ = C * K * (n : ℝ) ^ (5 * ε) * x := by field_simp

end AnisotropicLocalLaws
