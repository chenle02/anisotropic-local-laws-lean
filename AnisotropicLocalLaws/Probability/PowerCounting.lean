import Mathlib
import AnisotropicLocalLaws.LinearAlgebra.InverseTranspose
import AnisotropicLocalLaws.LinearAlgebra.RealNoiseNorm
import AnisotropicLocalLaws.Probability.CumulantRecursion
import AnisotropicLocalLaws.Probability.CutoffMoments
import AnisotropicLocalLaws.Probability.LeibnizCount

open scoped BigOperators Matrix Matrix.Norms.L2Operator
open Finset Matrix MeasureTheory ProbabilityTheory

/-! # Explicit cumulant constants and entry moment scales

`hkrConst` defines a scalar expansion constant depending only on the order.
`explicit_cumulant_bound` bounds cumulants using a recursive constant and moment scales.
`entry_moment_scale` derives the scale bounds from support, second, and fourth moments.
`inv_card_le_sq` compares the variance scale with the squared support bound.
-/

namespace AnisotropicLocalLaws.PowerCounting


open AnisotropicLocalLaws

open AnisotropicLocalLaws.CumulantRecursion

section Constants

/-- The scalar cumulant-expansion constant `(K + 2)² 2^(K + 1)`. -/
noncomputable def hkrConst (K : ℕ) : ℝ := ((K : ℝ) + 2) ^ 2 * 2 ^ (K + 1)

theorem hkrConst_nonneg (K : ℕ) : 0 ≤ hkrConst K := by unfold hkrConst; positivity

/-- The explicit constant of the moment-cumulant induction. -/
noncomputable def cumConst (Km : ℝ) : ℕ → ℝ
  | 0 => 0
  | r + 1 => cumConst Km r + Km + 2 ^ r * (cumConst Km r * Km)

theorem cumConst_nonneg {Km : ℝ} (hK : 0 ≤ Km) : ∀ r, 0 ≤ cumConst Km r
  | 0 => le_rfl
  | r + 1 => by
      have := cumConst_nonneg hK r
      rw [show cumConst Km (r + 1) = cumConst Km r + Km + 2 ^ r * (cumConst Km r * Km) from rfl]
      positivity

end Constants

section Explicit

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ}

/-- Moment scale bounds for a centered variable with exponential moments
near zero imply cumulant bounds with the explicit recursive constant `cumConst`. -/
theorem explicit_cumulant_bound {n q Km : ℝ} (hn : 0 < n) (hq : 0 < q)
    (hnq : n ^ (-(1 : ℝ)) ≤ q ^ (2 : ℝ)) [IsProbabilityMeasure μ]
    (h : (0 : ℝ) ∈ interior (integrableExpSet X μ)) (hK : 0 ≤ Km)
    (hmom : ∀ j, 2 ≤ j → |μ[X ^ j]| ≤ Km * scale n q j) (hc : μ[X] = 0) :
    ∀ r j, 2 ≤ j → j ≤ r → |cumulant j X μ| ≤ cumConst Km r * scale n q j := by
  intro r
  induction r with
  | zero => exact fun j hj hj0 => by omega
  | succ r ih =>
    intro j hj hjr
    have hs := scale_pos hn hq j
    have hC0 := cumConst_nonneg hK r
    rw [show cumConst Km (r + 1) = cumConst Km r + Km + 2 ^ r * (cumConst Km r * Km) from rfl]
    rcases Nat.lt_or_ge j (r + 1) with hlt | hge
    · refine (ih j hj (by omega)).trans ?_
      have hnn : (0 : ℝ) ≤ 2 ^ r * (cumConst Km r * Km) := by positivity
      exact mul_le_mul_of_nonneg_right (by linarith) hs.le
    · have hje : j = r + 1 := by omega
      subst hje
      rcases Nat.lt_or_ge r 2 with hr1 | hr2
      · have hr1' : r = 1 := by omega
        subst hr1'
        rw [show (1 : ℕ) + 1 = 2 from rfl, cumulant_two_eq_moment_of_centered h hc]
        refine (hmom 2 le_rfl).trans ?_
        have hnn : (0 : ℝ) ≤ 2 ^ (1 : ℕ) * (cumConst Km 1 * Km) := by positivity
        exact mul_le_mul_of_nonneg_right (by linarith) hs.le
      · refine (cumulant_succ_bound hn hq hnq h hC0 hK hr2 ih hmom hc).trans ?_
        exact mul_le_mul_of_nonneg_right (by linarith) hs.le

end Explicit

section EntryLaw

variable {p n : Type*}
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The entry `h_e` as a random variable. -/
def entryVar (X : Ω → Matrix n p ℝ) (e : n × p) : Ω → ℝ := fun ω => X ω e.1 e.2

theorem entry_interior {μ : Measure Ω} [IsFiniteMeasure μ] (X : Ω → Matrix n p ℝ) (q : ℝ)
    (hsupp : ∀ ω (e : n × p), |X ω e.1 e.2| ≤ q)
    (hXm : ∀ e : n × p, AEStronglyMeasurable (fun ω => X ω e.1 e.2) μ) (e : n × p) :
    (0 : ℝ) ∈ interior (integrableExpSet (entryVar X e) μ) := by
  have hu : integrableExpSet (entryVar X e) μ = Set.univ := by
    ext t
    simp only [integrableExpSet, Set.mem_setOf_eq, Set.mem_univ, iff_true]
    exact integrable_exp_mul_of_mem_Icc (a := -q) (b := q) (hXm e).aemeasurable
      (Filter.Eventually.of_forall fun ω => abs_le.mp (hsupp ω e))
  rw [hu, interior_univ]
  exact Set.mem_univ _

/-- `2|x|^3 ≤ a x^2 + x^4 / a` for `a > 0`. -/
theorem abs_cube_le {a : ℝ} (ha : 0 < a) (x : ℝ) : |x| ^ 3 ≤ (a * x ^ 2 + x ^ 4 / a) / 2 := by
  have h := sq_nonneg (a * |x| - x ^ 2)
  have hx2 : |x| ^ 2 = x ^ 2 := sq_abs x
  have e : (a * x ^ 2 + x ^ 4 / a) / 2 - |x| ^ 3 = (a * |x| - x ^ 2) ^ 2 / (2 * a) := by
    field_simp
    rw [← hx2]
    ring
  have : 0 ≤ (a * |x| - x ^ 2) ^ 2 / (2 * a) := by positivity
  linarith

theorem scale_two_eq {nn q : ℝ} : scale nn q 2 = nn ^ (-(1 : ℝ)) := by
  unfold scale
  delta scaleExp
  norm_num

theorem scale_three_eq {nn q : ℝ} : scale nn q 3 = nn ^ (-(3 / 2 : ℝ)) := by
  unfold scale
  delta scaleExp
  norm_num

theorem scale_ge_four_eq {nn q : ℝ} {j : ℕ} (hj : 4 ≤ j) :
    scale nn q j = nn ^ (-(2 : ℝ)) * q ^ (j - 4) := by
  unfold scale
  rw [scaleExp_of_four_le hj]
  congr 1
  rw [← Real.rpow_natCast]
  congr 1
  push_cast [Nat.cast_sub hj]
  ring

variable [Fintype n]

/-- A pointwise support bound, normalized second moment, and fourth-moment
bound give a bound of `(1 + M4)` times the truncation scale for each moment
of order at least two. -/
theorem entry_moment_scale {μ : Measure Ω} [IsProbabilityMeasure μ] (X : Ω → Matrix n p ℝ)
    (q M4 : ℝ) (hq : 0 < q) (hM4 : 0 ≤ M4) (hn : 0 < (Fintype.card n : ℝ))
    (hsupp : ∀ ω (e : n × p), |X ω e.1 e.2| ≤ q)
    (hXm : ∀ e : n × p, AEStronglyMeasurable (fun ω => X ω e.1 e.2) μ)
    (hvar : ∀ e : n × p, ∫ ω, X ω e.1 e.2 ^ 2 ∂μ = (Fintype.card n : ℝ)⁻¹)
    (h4 : ∀ e : n × p, ∫ ω, X ω e.1 e.2 ^ 4 ∂μ ≤ M4 / (Fintype.card n : ℝ) ^ 2)
    (e : n × p) (j : ℕ) (hj : 2 ≤ j) :
    |μ[entryVar X e ^ j]| ≤ (1 + M4) * scale (Fintype.card n : ℝ) q j := by
  set nn := (Fintype.card n : ℝ) with hnn
  set h := entryVar X e with hh
  have hb : ∀ ω, |h ω| ≤ q := fun ω => hsupp ω e
  have hm : AEStronglyMeasurable h μ := hXm e
  have hint : ∀ k : ℕ, Integrable (fun ω => h ω ^ k) μ := fun k =>
    Integrable.of_bound (hm.pow k) (q ^ k) (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hb ω) k)
  have hpow : μ[h ^ j] = ∫ ω, h ω ^ j ∂μ := by
    simp only [Pi.pow_apply]
  rw [hpow]
  have habs : |∫ ω, h ω ^ j ∂μ| ≤ ∫ ω, |h ω| ^ j ∂μ := by
    refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
    simp only [abs_pow]
  have hv : ∫ ω, h ω ^ 2 ∂μ = nn⁻¹ := hvar e
  have hf : ∫ ω, h ω ^ 4 ∂μ ≤ M4 / nn ^ 2 := h4 e
  rcases Nat.lt_or_ge j 3 with hj2 | hj3
  · have e2 : j = 2 := by omega
    subst e2
    rw [scale_two_eq, Real.rpow_neg_one, hv, abs_of_nonneg (by positivity)]
    have : 0 ≤ M4 * nn⁻¹ := by positivity
    nlinarith
  rcases Nat.lt_or_ge j 4 with hj3' | hj4
  · have e3 : j = 3 := by omega
    subst e3
    rw [scale_three_eq]
    set a : ℝ := nn ^ (-(1 / 2 : ℝ)) with ha
    have ha0 : 0 < a := Real.rpow_pos_of_pos hn _
    have hpt : ∀ ω, |h ω| ^ 3 ≤ (a * h ω ^ 2 + h ω ^ 4 / a) / 2 := fun ω => abs_cube_le ha0 _
    have hI : ∫ ω, |h ω| ^ 3 ∂μ ≤ ∫ ω, (a * h ω ^ 2 + h ω ^ 4 / a) / 2 ∂μ := by
      refine integral_mono ?_ ?_ hpt
      · exact Integrable.of_bound (hm.norm.pow 3) (q ^ 3) (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_pow, abs_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hb ω) 3)
      · exact (((hint 2).const_mul a).add ((hint 4).div_const a)).div_const 2
    have hE : ∫ ω, (a * h ω ^ 2 + h ω ^ 4 / a) / 2 ∂μ =
        (a * ∫ ω, h ω ^ 2 ∂μ + (∫ ω, h ω ^ 4 ∂μ) / a) / 2 := by
      rw [integral_div, integral_add ((hint 2).const_mul a) ((hint 4).div_const a),
        integral_const_mul, integral_div]
    have hk1 : a * nn⁻¹ = nn ^ (-(3 / 2 : ℝ)) := by
      rw [ha, ← Real.rpow_neg_one, ← Real.rpow_add hn]; norm_num
    have hk2 : 1 / nn ^ 2 / a = nn ^ (-(3 / 2 : ℝ)) := by
      rw [ha, ← Real.rpow_natCast, div_div, ← Real.rpow_add hn, one_div, ← Real.rpow_neg hn.le]
      norm_num
    have hs0 : 0 < nn ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos hn _
    have hf' : (∫ ω, h ω ^ 4 ∂μ) / a ≤ M4 * nn ^ (-(3 / 2 : ℝ)) := by
      rw [← hk2, div_le_iff₀ ha0]
      have : M4 * (1 / nn ^ 2 / a) * a = M4 / nn ^ 2 := by field_simp
      rw [this]; exact hf
    refine habs.trans (hI.trans ?_)
    rw [hE, hv, hk1]
    nlinarith
  · rw [scale_ge_four_eq hj4]
    have hpt : ∀ ω, |h ω| ^ j ≤ q ^ (j - 4) * h ω ^ 4 := by
      intro ω
      have e1 : |h ω| ^ j = |h ω| ^ (j - 4) * |h ω| ^ 4 := by rw [← pow_add]; congr 1; omega
      rw [e1, show |h ω| ^ 4 = h ω ^ 4 by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs,
        ← pow_mul]]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hb ω) _) (by positivity)
    have hI : ∫ ω, |h ω| ^ j ∂μ ≤ ∫ ω, q ^ (j - 4) * h ω ^ 4 ∂μ := by
      refine integral_mono ?_ ((hint 4).const_mul _) hpt
      exact Integrable.of_bound (hm.norm.pow j) (q ^ j) (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_pow, abs_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hb ω) j)
    rw [integral_const_mul] at hI
    have hn2 : nn ^ (-(2 : ℝ)) = 1 / nn ^ 2 := by
      rw [Real.rpow_neg hn.le, Real.rpow_two, one_div]
    rw [hn2]
    have hq0 : 0 ≤ q ^ (j - 4) := by positivity
    have h1 : q ^ (j - 4) * ∫ ω, h ω ^ 4 ∂μ ≤ q ^ (j - 4) * (M4 / nn ^ 2) :=
      mul_le_mul_of_nonneg_left hf hq0
    have h2 : q ^ (j - 4) * (M4 / nn ^ 2) ≤ (1 + M4) * (1 / nn ^ 2 * q ^ (j - 4)) := by
      have : 0 ≤ q ^ (j - 4) / nn ^ 2 := by positivity
      have e : q ^ (j - 4) * (M4 / nn ^ 2) = M4 * (q ^ (j - 4) / nn ^ 2) := by ring
      have e' : (1 + M4) * (1 / nn ^ 2 * q ^ (j - 4)) = (1 + M4) * (q ^ (j - 4) / nn ^ 2) := by
        ring
      rw [e, e']
      nlinarith
    linarith

/-- `n^{-1} ≤ q^2`: the variance and the support bound. -/
theorem inv_card_le_sq {μ : Measure Ω} [IsProbabilityMeasure μ] (X : Ω → Matrix n p ℝ) (q : ℝ)
    (hsupp : ∀ ω (e : n × p), |X ω e.1 e.2| ≤ q)
    (hXm : ∀ e : n × p, AEStronglyMeasurable (fun ω => X ω e.1 e.2) μ)
    (hvar : ∀ e : n × p, ∫ ω, X ω e.1 e.2 ^ 2 ∂μ = (Fintype.card n : ℝ)⁻¹) (e : n × p) :
    (Fintype.card n : ℝ)⁻¹ ≤ q ^ 2 := by
  rw [← hvar e]
  have hq : ∀ ω, X ω e.1 e.2 ^ 2 ≤ q ^ 2 := fun ω => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hsupp ω e) 2
  calc ∫ ω, X ω e.1 e.2 ^ 2 ∂μ ≤ ∫ _ω, q ^ 2 ∂μ :=
        integral_mono (Integrable.of_bound ((hXm e).pow 2) (q ^ 2)
          (Filter.Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hq ω))
          (integrable_const _) hq
    _ = q ^ 2 := by simp

/-- `q > 0` from `E h^2 = n^{-1}` and `|h| ≤ q`, when an entry exists. -/
theorem q_pos_of_var {μ : Measure Ω} [IsProbabilityMeasure μ] (X : Ω → Matrix n p ℝ) (q : ℝ)
    (hn : 0 < (Fintype.card n : ℝ)) (hsupp : ∀ ω (e : n × p), |X ω e.1 e.2| ≤ q)
    (hXm : ∀ e : n × p, AEStronglyMeasurable (fun ω => X ω e.1 e.2) μ)
    (hvar : ∀ e : n × p, ∫ ω, X ω e.1 e.2 ^ 2 ∂μ = (Fintype.card n : ℝ)⁻¹) (e : n × p) :
    0 < q := by
  have h1 := inv_card_le_sq X q hsupp hXm hvar e
  have hΩ : Nonempty Ω := by
    by_contra h
    haveI : IsEmpty Ω := not_nonempty_iff.mp h
    have := IsProbabilityMeasure.ne_zero μ
    exact this (Subsingleton.elim _ _)
  obtain ⟨ω⟩ := hΩ
  have hq0 : 0 ≤ q := (abs_nonneg _).trans (hsupp ω e)
  rcases hq0.lt_or_eq with h | h
  · exact h
  · rw [← h] at h1; have := inv_pos.mpr hn; nlinarith

end EntryLaw


end AnisotropicLocalLaws.PowerCounting
