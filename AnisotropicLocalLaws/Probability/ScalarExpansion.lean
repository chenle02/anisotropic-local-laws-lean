import Mathlib
import AnisotropicLocalLaws.LinearAlgebra.Diagonalization
import AnisotropicLocalLaws.LinearAlgebra.EigenvalueNorm
import AnisotropicLocalLaws.LinearAlgebra.GapInverse
import AnisotropicLocalLaws.LinearAlgebra.HermitianEigenvalueBound
import AnisotropicLocalLaws.LinearAlgebra.RealComplexNorm
import AnisotropicLocalLaws.LinearAlgebra.RealMapNorm
import AnisotropicLocalLaws.Probability.MomentHolder
import AnisotropicLocalLaws.Probability.PowerCounting

/-! # Scalar cumulant expansion for bounded variables

`absolute_moment_product` bounds a product of moments by the moment at the combined order.
`cumulant_absolute_moment` bounds each cumulant by an absolute moment.
`scalar_expansion` gives a Taylor-based remainder bound for the cumulant expansion.
`centered_sum_ae` removes the first cumulant when the variable is centered.
-/

open MeasureTheory ProbabilityTheory Finset Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator
set_option maxHeartbeats 1600000

noncomputable section
namespace AnisotropicLocalLaws.ScalarExpansion

open AnisotropicLocalLaws.MomentHolder
open AnisotropicLocalLaws.CumulantRecursion

/-- Products of absolute moments of one bounded variable collapse at their total order. -/
theorem absolute_moment_product
    {Ω : Type*}
     [MeasurableSpace Ω]

    (ν : Measure Ω)
    [IsProbabilityMeasure ν]
    (h : Ω → ℝ)
    (q : ℝ)
    (hh : Measurable h)
    (hq : ∀ b, |h b| ≤ q)
    (a b : ℕ)
    : (∫ ω, |h ω| ^ a ∂ν) * (∫ ω, |h ω| ^ b ∂ν) ≤
      ∫ ω, |h ω| ^ (a + b) ∂ν := by
  by_cases hab : a + b = 0
  · have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    simp [ha, hb]
  have hp : 0 < a + b := Nat.pos_of_ne_zero hab
  have hd : StronglyMeasurable (fun ω => (h ω : ℂ)) :=
    (Complex.measurable_ofReal.comp hh).stronglyMeasurable
  have ha := moment_holder (μ := ν) hd q (by simpa using hq) (Nat.le_add_right a b) hp
  have hb := moment_holder (μ := ν) hd q (by simpa using hq) (Nat.le_add_left b a) hp
  simp only [Complex.norm_real, Real.norm_eq_abs, Nat.cast_add] at ha hb
  have hMa : 0 ≤ ∫ ω, |h ω| ^ a ∂ν := integral_nonneg fun _ => by positivity
  have hMb : 0 ≤ ∫ ω, |h ω| ^ b ∂ν := integral_nonneg fun _ => by positivity
  have hM : 0 ≤ ∫ ω, |h ω| ^ (a + b) ∂ν := integral_nonneg fun _ => by positivity
  calc
    _ ≤ (∫ ω, |h ω| ^ (a + b) ∂ν) ^ ((a : ℝ) / (a + b)) *
        (∫ ω, |h ω| ^ (a + b) ∂ν) ^ ((b : ℝ) / (a + b)) :=
      mul_le_mul ha hb hMb (Real.rpow_nonneg hM _)
    _ = _ := by
      rw [← Real.rpow_add_of_nonneg hM (div_nonneg (by positivity) (by positivity))
        (div_nonneg (by positivity) (by positivity))]
      rw [show (a : ℝ) / (a + b) + (b : ℝ) / (a + b) = 1 by
        have hne : (a + b : ℝ) ≠ 0 := by exact_mod_cast hab
        field_simp]
      exact Real.rpow_one _

/-- For `j ≤ n`, the product `choose n j * (j + 1)!` is at most `(n + 1)!`. -/
theorem choose_factorial_bound
    (n j : ℕ)
    (hj : j ≤ n)
    : (n.choose j : ℝ) * ((j + 1).factorial : ℝ) ≤ ((n + 1).factorial : ℝ) := by
  have he := Nat.choose_mul_factorial_mul_factorial hj
  have hf : 1 ≤ (n - j).factorial := Nat.factorial_pos _
  have hx : n.choose j * j.factorial ≤ n.factorial := by nlinarith
  have hj1 : j + 1 ≤ n + 1 := by omega
  have hz := Nat.mul_le_mul hj1 hx
  simpa [Nat.factorial_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
    using (Nat.cast_le (α := ℝ).mpr hz)

theorem sum_two_powers
    (n : ℕ)
    : (∑ j ∈ range n, (2 : ℝ) ^ j) = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, pow_succ]; ring

/-- An explicit absolute-moment cumulant estimate, without a centering premise. -/
theorem cumulant_absolute_moment
    {Ω : Type*}
     [MeasurableSpace Ω]

    (ν : Measure Ω)
    [IsProbabilityMeasure ν]
    (h : Ω → ℝ)
    (q : ℝ)
    (hh : Measurable h)
    (hq : ∀ b, |h b| ≤ q)
    (n : ℕ)
    : |cumulant (n + 1) h ν| ≤ ((n + 1).factorial : ℝ) * 2 ^ n *
      ∫ ω, |h ω| ^ (n + 1) ∂ν := by
  have hint := zero_mem_interior_expSet (ν := ν) hh hq
  have hmom (r : ℕ) : |ν[h ^ r]| ≤ ∫ ω, |h ω| ^ r ∂ν := by
    rw [moment_eq]
    simpa only [abs_pow] using (abs_integral_le_integral_abs (μ := ν) (f := fun ω => h ω ^ r))
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hterm : ∀ j ∈ range n,
        (n.choose j : ℝ) * |cumulant (j + 1) h ν| * |ν[h ^ (n - j)]| ≤
        ((n + 1).factorial : ℝ) * 2 ^ j * ∫ ω, |h ω| ^ (n + 1) ∂ν := by
      intro j hj
      have hjn : j < n := mem_range.mp hj
      have hprod := absolute_moment_product ν h q hh hq (j + 1) (n - j)
      rw [show j + 1 + (n - j) = n + 1 by omega] at hprod
      calc
        _ ≤ (n.choose j : ℝ) *
            (((j + 1).factorial : ℝ) * 2 ^ j * ∫ ω, |h ω| ^ (j + 1) ∂ν) *
            (∫ ω, |h ω| ^ (n - j) ∂ν) := by
          gcongr
          · exact ih j hjn
          · exact hmom _
        _ = ((n.choose j : ℝ) * ((j + 1).factorial : ℝ)) * 2 ^ j *
            ((∫ ω, |h ω| ^ (j + 1) ∂ν) * (∫ ω, |h ω| ^ (n - j) ∂ν)) := by ring
        _ ≤ ((n + 1).factorial : ℝ) * 2 ^ j * ∫ ω, |h ω| ^ (n + 1) ∂ν := by
          gcongr
          · exact choose_factorial_bound n j hjn.le
    calc
      _ ≤ |ν[h ^ (n + 1)]| + ∑ j ∈ range n,
          (n.choose j : ℝ) * |cumulant (j + 1) h ν| * |ν[h ^ (n - j)]| :=
        abs_cumulant_succ_le hint n
      _ ≤ (∫ ω, |h ω| ^ (n + 1) ∂ν) + ∑ j ∈ range n,
          ((n + 1).factorial : ℝ) * 2 ^ j * ∫ ω, |h ω| ^ (n + 1) ∂ν :=
        add_le_add (hmom _) (sum_le_sum hterm)
      _ = (1 + ((n + 1).factorial : ℝ) * (2 ^ n - 1)) *
          ∫ ω, |h ω| ^ (n + 1) ∂ν := by
        rw [← sum_mul, ← mul_sum, sum_two_powers]; ring
      _ ≤ _ := by
        have hf : (1 : ℝ) ≤ (n + 1).factorial := by exact_mod_cast Nat.factorial_pos (n + 1)
        have hM : 0 ≤ ∫ ω, |h ω| ^ (n + 1) ∂ν := integral_nonneg fun _ => by positivity
        exact mul_le_mul_of_nonneg_right (by nlinarith) hM


/-- For a bounded measurable variable and a smooth complex-valued function,
the cumulant expansion through order `K` has remainder at most
`hkrConst K * E |h|^(K + 2) * S`, where `S` bounds the next derivative. -/
theorem scalar_expansion
    {Ω : Type*}
     [MeasurableSpace Ω]

    (ν : Measure Ω)
    [IsProbabilityMeasure ν]
    (h : Ω → ℝ)
    (q S : ℝ)
    (hq0 : 0 ≤ q)
    (hh : Measurable h)
    (hq : ∀ b, |h b| ≤ q)
    (K : ℕ)
    (f : ℝ → ℂ)
    (hf : ∀ k : ℕ, ContDiff ℝ k f)
    (hS : ∀ t, |t| ≤ q → ‖iteratedDeriv (K + 1) f t‖ ≤ S)
    : ‖(∫ b, (h b : ℂ) * f (h b) ∂ν) - ∑ k ∈ range (K + 1),
        ((cumulant (k + 1) h ν / (Nat.factorial k : ℝ) : ℝ) : ℂ) *
          ∫ b, iteratedDeriv k f (h b) ∂ν‖ ≤
      PowerCounting.hkrConst K * (∫ b, |h b| ^ (K + 2) ∂ν) * S := by
  have hint := zero_mem_interior_expSet (ν := ν) hh hq
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0 (by simpa using hq0))
  -- remainders
  set r : ℕ → ℝ → ℂ := fun k t =>
    iteratedDeriv k f t - taylorAt (iteratedDeriv k f) (K - k) t
  have hrb : ∀ k, k ≤ K → ∀ t, |t| ≤ q → ‖r k t‖ ≤ S * |t| ^ (K - k + 1) := by
    intro k hk t ht
    refine taylor_remainder (K - k) (iteratedDeriv k f) (contDiff_iteratedDeriv_all f hf k)
      q S (fun s hs => ?_) t ht
    rw [iteratedDeriv_iteratedDeriv_apply, show K - k + 1 + k = K + 1 by omega]
    exact hS s hs
  have hcont : ∀ k, Continuous (iteratedDeriv k f) := fun k =>
    (hf k).continuous_iteratedDeriv' k
  have hcontT : ∀ k j, Continuous (taylorAt (iteratedDeriv k f) j) := by
    intro k j
    unfold taylorAt
    refine continuous_finsetSum _ fun i _ => ?_
    exact continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_pow i).div_const _))
  have hintD : ∀ k, Integrable (fun b => iteratedDeriv k f (h b)) ν := fun k =>
    integrable_comp_of_bound hh hq _ (hcont k)
  have hintT : ∀ k j, Integrable (fun b => taylorAt (iteratedDeriv k f) j (h b)) ν :=
    fun k j => integrable_comp_of_bound hh hq _ (hcontT k j)
  have hintR : ∀ k, Integrable (fun b => r k (h b)) ν := fun k => (hintD k).sub (hintT k _)
  have hcid : Continuous (fun t : ℝ => (t : ℂ)) := Complex.continuous_ofReal
  have hintHF : Integrable (fun b => (h b : ℂ) * f (h b)) ν :=
    integrable_comp_of_bound hh hq (fun t => (t : ℂ) * f t)
      (hcid.mul (by simpa using hcont 0))
  have hintHT : Integrable (fun b => (h b : ℂ) * taylorAt f K (h b)) ν :=
    integrable_comp_of_bound hh hq (fun t => (t : ℂ) * taylorAt f K t)
      (hcid.mul (by simpa using hcontT 0 K))
  -- the integrals of the derivatives
  have hD : ∀ k, k ≤ K → ∫ b, iteratedDeriv k f (h b) ∂ν = (∑ i ∈ range (K - k + 1),
      iteratedDeriv (k + i) f 0 * (((∫ b, h b ^ i ∂ν) / (Nat.factorial i : ℝ) : ℝ) : ℂ)) +
        ∫ b, r k (h b) ∂ν := by
    intro k _
    rw [← integral_taylor_moment hh hq f k (K - k), ← integral_add (hintT k _) (hintR k)]
    congr 1; funext b; simp only [r]; ring
  have hHF : ∫ b, (h b : ℂ) * f (h b) ∂ν = (∑ j ∈ range (K + 1), iteratedDeriv j f 0 *
      (((∫ b, h b ^ (j + 1) ∂ν) / (Nat.factorial j : ℝ) : ℝ) : ℂ)) +
        ∫ b, (h b : ℂ) * r 0 (h b) ∂ν := by
    rw [← integral_mul_taylor_moment hh hq f K]
    have hi : Integrable (fun b => (h b : ℂ) * r 0 (h b)) ν := by
      have := hintHF.sub hintHT
      refine this.congr (Filter.Eventually.of_forall fun b => ?_)
      simp only [r, iteratedDeriv_zero, Nat.sub_zero, Pi.sub_apply]
      ring
    rw [← integral_add hintHT hi]
    congr 1; funext b; simp only [r, iteratedDeriv_zero, Nat.sub_zero]; ring
  -- the remainder identity
  have hR : (∫ b, (h b : ℂ) * f (h b) ∂ν) - ∑ k ∈ range (K + 1),
      ((CumulantRecursion.cumulant (k + 1) h ν / (Nat.factorial k : ℝ) : ℝ) : ℂ) *
        ∫ b, iteratedDeriv k f (h b) ∂ν =
      (∫ b, (h b : ℂ) * r 0 (h b) ∂ν) - ∑ k ∈ range (K + 1),
        ((CumulantRecursion.cumulant (k + 1) h ν / (Nat.factorial k : ℝ) : ℝ) : ℂ) *
          ∫ b, r k (h b) ∂ν := by
    rw [hHF, moment_side_eq hh hq f K]
    have e : ∀ k ∈ range (K + 1),
        ((CumulantRecursion.cumulant (k + 1) h ν / (Nat.factorial k : ℝ) : ℝ) : ℂ) *
          ∫ b, iteratedDeriv k f (h b) ∂ν =
        ((CumulantRecursion.cumulant (k + 1) h ν / (Nat.factorial k : ℝ) : ℝ) : ℂ) *
          (∑ i ∈ range (K - k + 1), iteratedDeriv (k + i) f 0 *
            (((∫ b, h b ^ i ∂ν) / (Nat.factorial i : ℝ) : ℝ) : ℂ)) +
        ((CumulantRecursion.cumulant (k + 1) h ν / (Nat.factorial k : ℝ) : ℝ) : ℂ) *
          ∫ b, r k (h b) ∂ν := by
      intro k hk
      rw [hD k (Nat.lt_succ_iff.mp (mem_range.mp hk)), mul_add]
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib]
    ring
  rw [hR]
  set M := ∫ b, |h b| ^ (K + 2) ∂ν
  have hM : 0 ≤ M := integral_nonneg fun b => by positivity
  have hfirst : ‖∫ b, (h b : ℂ) * r 0 (h b) ∂ν‖ ≤ S * M := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have hb : ∀ b, ‖(h b : ℂ) * r 0 (h b)‖ ≤ S * |h b| ^ (K + 2) := by
      intro b
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hb := hrb 0 (Nat.zero_le _) (h b) (hq b)
      rw [Nat.sub_zero] at hb
      calc |h b| * ‖r 0 (h b)‖ ≤ |h b| * (S * |h b| ^ (K + 1)) :=
            mul_le_mul_of_nonneg_left hb (abs_nonneg _)
        _ = S * |h b| ^ (K + 2) := by ring
    have hi : Integrable (fun b => (h b : ℂ) * r 0 (h b)) ν := by
      refine (hintHF.sub hintHT).congr (Filter.Eventually.of_forall fun b => ?_)
      simp only [r, iteratedDeriv_zero, Nat.sub_zero, Pi.sub_apply]
      ring
    calc ∫ b, ‖(h b : ℂ) * r 0 (h b)‖ ∂ν ≤ ∫ b, S * |h b| ^ (K + 2) ∂ν :=
          integral_mono hi.norm ((integrable_absPow_of_bound hh hq _).const_mul _) hb
      _ = S * M := integral_const_mul _ _
  have hterm : ∀ k ∈ range (K + 1),
      ‖((cumulant (k + 1) h ν / (Nat.factorial k : ℝ) : ℝ) : ℂ) *
        ∫ b, r k (h b) ∂ν‖ ≤ ((K : ℝ) + 1) * 2 ^ K * S * M := by
    intro k hk
    have hkK : k ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hRk : ‖∫ b, r k (h b) ∂ν‖ ≤ S * ∫ b, |h b| ^ (K - k + 1) ∂ν := by
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [← integral_const_mul]
      exact integral_mono (hintR k).norm ((integrable_absPow_of_bound hh hq _).const_mul _)
        fun b => hrb k hkK (h b) (hq b)
    have hkap : |cumulant (k + 1) h ν / (Nat.factorial k : ℝ)| ≤
        ((k : ℝ) + 1) * 2 ^ k * ∫ b, |h b| ^ (k + 1) ∂ν := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < Nat.factorial k)]
      refine (div_le_div_of_nonneg_right (cumulant_absolute_moment ν h q hh hq k)
        (by positivity)).trans_eq ?_
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hn : (Nat.factorial k : ℝ) ≠ 0 := by positivity
      field_simp
    have hprod := absolute_moment_product ν h q hh hq (k + 1) (K - k + 1)
    rw [show k + 1 + (K - k + 1) = K + 2 by omega] at hprod
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ (((k : ℝ) + 1) * 2 ^ k * ∫ b, |h b| ^ (k + 1) ∂ν) *
          (S * ∫ b, |h b| ^ (K - k + 1) ∂ν) :=
        mul_le_mul hkap hRk (norm_nonneg _) (by positivity)
      _ = ((k : ℝ) + 1) * 2 ^ k * S *
          ((∫ b, |h b| ^ (k + 1) ∂ν) * (∫ b, |h b| ^ (K - k + 1) ∂ν)) := by ring
      _ ≤ ((k : ℝ) + 1) * 2 ^ k * S * M :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
      _ ≤ _ := by
        have hp : (2 : ℝ) ^ k ≤ 2 ^ K := pow_le_pow_right₀ (by norm_num) hkK
        gcongr
  have hsum := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_succ] at hsum
  refine (norm_sub_le _ _).trans ?_
  have hC : 1 + ((K : ℝ) + 1) ^ 2 * 2 ^ K ≤ PowerCounting.hkrConst K := by
    unfold PowerCounting.hkrConst
    have hp : (1 : ℝ) ≤ 2 ^ K := one_le_pow₀ (by norm_num)
    have hK0 : (0 : ℝ) ≤ K := by positivity
    calc
      1 + ((K : ℝ) + 1) ^ 2 * 2 ^ K ≤ 2 ^ K + ((K : ℝ) + 1) ^ 2 * 2 ^ K :=
        by linarith
      _ = (1 + ((K : ℝ) + 1) ^ 2) * 2 ^ K := by ring
      _ ≤ (2 * ((K : ℝ) + 2) ^ 2) * 2 ^ K :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = ((K : ℝ) + 2) ^ 2 * 2 ^ (K + 1) := by rw [pow_succ (2 : ℝ) K]; ring
  have hCM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hM) hS0
  calc
    _ ≤ S * M + ((K : ℝ) + 1) * (((K : ℝ) + 1) * 2 ^ K * S * M) :=
      add_le_add hfirst hsum
    _ = (1 + ((K : ℝ) + 1) ^ 2 * 2 ^ K) * M * S := by ring
    _ ≤ _ := hCM


/-- Centering removes precisely the order-zero summand; no other term changes. -/
theorem centered_sum_ae
    {Ω : Type*}
     [MeasurableSpace Ω]

    (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (h : Ω → ℝ)
    (hh : AEStronglyMeasurable h μ)
    (q : ℝ)
    (hsupp : ∀ ω, |h ω| ≤ q)
    (hmean : ∫ ω, h ω ∂μ = 0)
    (K : ℕ)
    (a : ℕ → ℂ)
    : (∑ k ∈ range (K + 1), ((cumulant (k + 1) h μ / (k.factorial : ℝ) : ℝ) : ℂ) * a k) =
      ∑ k ∈ Finset.Icc 1 K, ((cumulant (k + 1) h μ / (k.factorial : ℝ) : ℝ) : ℂ) * a k := by
  have hc := cumulant_one_eq_zero_of_centered (Lyapunov.zero_mem_interior_expSet hh hsupp) hmean
  have hr : range (K + 1) = insert 0 (Finset.Icc 1 K) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hr, sum_insert (by simp), show 0 + 1 = 1 by rfl, hc]
  simp

end AnisotropicLocalLaws.ScalarExpansion
