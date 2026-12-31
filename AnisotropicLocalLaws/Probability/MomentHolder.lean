import Mathlib
import AnisotropicLocalLaws.LinearAlgebra.InverseTranspose
import AnisotropicLocalLaws.LinearAlgebra.RealNoiseNorm
import AnisotropicLocalLaws.Probability.CumulantRecursion
import AnisotropicLocalLaws.Probability.LeibnizCount

/-! # Taylor moments and Lyapunov inequality

`taylorAt` defines the Taylor polynomial at zero for a complex-valued real function.
`taylor_remainder` bounds its remainder using a derivative bound.
`moment_side_eq` reorganizes Taylor moments by the moment–cumulant recursion.
`moment_holder` compares moments of a bounded complex variable on a probability space.
-/

open scoped BigOperators Matrix Matrix.Norms.L2Operator
open Finset MeasureTheory ProbabilityTheory

namespace AnisotropicLocalLaws.MomentHolder

section Taylor

theorem abs_le_of_mem_uIcc_zero {x t : ℝ} (hx : x ∈ Set.uIcc (0 : ℝ) t) : |x| ≤ |t| := by
  rcases Set.mem_uIcc.mp hx with h | h
  · rw [abs_of_nonneg h.1, abs_of_nonneg (h.1.trans h.2)]; exact h.2
  · rw [abs_of_nonpos h.2, abs_of_nonpos (h.1.trans h.2)]; linarith [h.1]

/-- The Taylor polynomial of `g` at `0` of order `j`, `∑_{i ≤ j} g^{(i)}(0) t^i / i!`. -/
noncomputable def taylorAt (g : ℝ → ℂ) (j : ℕ) (t : ℝ) : ℂ :=
  ∑ i ∈ range (j + 1), iteratedDeriv i g 0 * (((t ^ i / (Nat.factorial i : ℝ) : ℝ)) : ℂ)

theorem taylorAt_zero (g : ℝ → ℂ) (j : ℕ) : taylorAt g j 0 = g 0 := by
  unfold taylorAt
  rw [Finset.sum_range_succ']
  simp

theorem hasDerivAt_monomial (i : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (((s ^ (i + 1) / (Nat.factorial (i + 1) : ℝ) : ℝ)) : ℂ))
      (((t ^ i / (Nat.factorial i : ℝ) : ℝ)) : ℂ) t := by
  have h1 : HasDerivAt (fun s : ℝ => s ^ (i + 1) / (Nat.factorial (i + 1) : ℝ))
      (((i + 1 : ℕ) : ℝ) * t ^ i / (Nat.factorial (i + 1) : ℝ)) t := by
    have := (hasDerivAt_pow (i + 1) t).div_const (Nat.factorial (i + 1) : ℝ)
    simpa using this
  have h2 : ((i + 1 : ℕ) : ℝ) * t ^ i / (Nat.factorial (i + 1) : ℝ) =
      t ^ i / (Nat.factorial i : ℝ) := by
    rw [Nat.factorial_succ]
    have : (Nat.factorial i : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  rw [h2] at h1
  exact h1.ofReal_comp

theorem hasDerivAt_taylorAt (g : ℝ → ℂ) (j : ℕ) (t : ℝ) :
    HasDerivAt (taylorAt g (j + 1)) (taylorAt (deriv g) j t) t := by
  have he : taylorAt g (j + 1) = fun s => (∑ i ∈ range (j + 1),
      iteratedDeriv (i + 1) g 0 * (((s ^ (i + 1) / (Nat.factorial (i + 1) : ℝ) : ℝ)) : ℂ)) +
        iteratedDeriv 0 g 0 * (((s ^ 0 / (Nat.factorial 0 : ℝ) : ℝ)) : ℂ) := by
    funext s
    unfold taylorAt
    rw [Finset.sum_range_succ']
  rw [he]
  have hsum : HasDerivAt (fun s => ∑ i ∈ range (j + 1),
      iteratedDeriv (i + 1) g 0 * (((s ^ (i + 1) / (Nat.factorial (i + 1) : ℝ) : ℝ)) : ℂ))
      (∑ i ∈ range (j + 1), iteratedDeriv (i + 1) g 0 *
        (((t ^ i / (Nat.factorial i : ℝ) : ℝ)) : ℂ)) t := by
    apply HasDerivAt.fun_sum
    intro i _
    exact (hasDerivAt_monomial i t).const_mul _
  have hc : HasDerivAt (fun s : ℝ => iteratedDeriv 0 g 0 *
      (((s ^ 0 / (Nat.factorial 0 : ℝ) : ℝ)) : ℂ)) 0 t := by
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, Complex.ofReal_one,
      mul_one]
    exact hasDerivAt_const _ _
  have := hsum.add hc
  rw [add_zero] at this
  have heq : taylorAt (deriv g) j t = ∑ i ∈ range (j + 1), iteratedDeriv (i + 1) g 0 *
      (((t ^ i / (Nat.factorial i : ℝ) : ℝ)) : ℂ) := by
    unfold taylorAt
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [iteratedDeriv_succ']
  rw [heq]
  exact this

/-- For a smooth complex-valued real function with
`‖g⁽ʲ⁺¹⁾‖ ≤ S` on `[-q, q]`, the degree-`j` Taylor remainder
has norm at most `S |t|^(j + 1)` for `|t| ≤ q`. -/
theorem taylor_remainder (j : ℕ) : ∀ (g : ℝ → ℂ), (∀ k : ℕ, ContDiff ℝ k g) →
    ∀ (q S : ℝ), (∀ s, |s| ≤ q → ‖iteratedDeriv (j + 1) g s‖ ≤ S) →
      ∀ t, |t| ≤ q → ‖g t - taylorAt g j t‖ ≤ S * |t| ^ (j + 1) := by
  induction j with
  | zero =>
    intro g hg q S hS t ht
    have hseg : ∀ x ∈ Set.uIcc (0 : ℝ) t, |x| ≤ q := by
      intro x hx
      exact (abs_le_of_mem_uIcc_zero hx).trans ht
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) t,
        HasDerivWithinAt g (deriv g x) (Set.uIcc (0 : ℝ) t) x := by
      intro x _
      exact (((hg 1).differentiable (by norm_num)) x).hasDerivAt.hasDerivWithinAt
    have hb : ∀ x ∈ Set.uIcc (0 : ℝ) t, ‖deriv g x‖ ≤ S := by
      intro x hx
      have := hS x (hseg x hx)
      rwa [zero_add, iteratedDeriv_one] at this
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_uIcc 0 t)
      Set.left_mem_uIcc Set.right_mem_uIcc
    rw [taylorAt]
    simpa [Real.norm_eq_abs] using h
  | succ j ih =>
    intro g hg q S hS t ht
    have hg1 : ∀ k : ℕ, ContDiff ℝ k (deriv g) := fun k => (hg (k + 1)).deriv'
    have hS1 : ∀ s, |s| ≤ q → ‖iteratedDeriv (j + 1) (deriv g) s‖ ≤ S := by
      intro s hs
      have := hS s hs
      rwa [iteratedDeriv_succ'] at this
    have hseg : ∀ x ∈ Set.uIcc (0 : ℝ) t, |x| ≤ |t| := fun x hx =>
      abs_le_of_mem_uIcc_zero hx
    set e : ℝ → ℂ := fun s => g s - taylorAt g (j + 1) s
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) t,
        HasDerivWithinAt e (deriv g x - taylorAt (deriv g) j x) (Set.uIcc (0 : ℝ) t) x := by
      intro x _
      have h1 := (((hg 1).differentiable (by norm_num)) x).hasDerivAt
      exact (h1.sub (hasDerivAt_taylorAt g j x)).hasDerivWithinAt
    have hb : ∀ x ∈ Set.uIcc (0 : ℝ) t,
        ‖deriv g x - taylorAt (deriv g) j x‖ ≤ S * |t| ^ (j + 1) := by
      intro x hx
      have hx1 := hseg x hx
      have h1 := ih (deriv g) hg1 q S hS1 x (hx1.trans ht)
      have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0 (by
        have := abs_nonneg t; simp; linarith))
      exact h1.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) hx1 _) hS0)
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_uIcc 0 t)
      Set.left_mem_uIcc Set.right_mem_uIcc
    have he0 : e 0 = 0 := by simp [e, taylorAt_zero]
    rw [he0, sub_zero, sub_zero, Real.norm_eq_abs] at h
    calc ‖g t - taylorAt g (j + 1) t‖ = ‖e t‖ := rfl
      _ ≤ S * |t| ^ (j + 1) * |t| := h
      _ = S * |t| ^ (j + 1 + 1) := by ring

end Taylor

section Scalar

variable {β : Type*} [MeasurableSpace β] {ν : Measure β} [IsProbabilityMeasure ν] {h : β → ℝ}

theorem integrable_pow_of_bound {q : ℝ} (hh : Measurable h) (hq : ∀ b, |h b| ≤ q) (j : ℕ) :
    Integrable (fun b => h b ^ j) ν := by
  refine Integrable.of_bound (hh.pow_const j).aestronglyMeasurable (q ^ j)
    (Filter.Eventually.of_forall fun b => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hq b) j

theorem integrable_absPow_of_bound {q : ℝ} (hh : Measurable h) (hq : ∀ b, |h b| ≤ q)
    (j : ℕ) : Integrable (fun b => |h b| ^ j) ν := by
  refine Integrable.of_bound ((continuous_abs.measurable.comp hh).pow_const j).aestronglyMeasurable (q ^ j)
    (Filter.Eventually.of_forall fun b => ?_)
  rw [Real.norm_eq_abs, abs_pow, abs_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hq b) j

theorem integrable_comp_of_bound {q : ℝ} (hh : Measurable h) (hq : ∀ b, |h b| ≤ q)
    (f : ℝ → ℂ) (hf : Continuous f) : Integrable (fun b => f (h b)) ν := by
  obtain ⟨Cf, hCf⟩ := (isCompact_Icc (a := -q) (b := q)).exists_bound_of_continuousOn
    hf.continuousOn
  refine Integrable.of_bound (hf.measurable.comp hh).aestronglyMeasurable Cf
    (Filter.Eventually.of_forall fun b => hCf _ ?_)
  exact abs_le.mp (hq b)

theorem zero_mem_interior_expSet {q : ℝ} (hh : Measurable h) (hq : ∀ b, |h b| ≤ q) :
    (0 : ℝ) ∈ interior (integrableExpSet h ν) := by
  have huniv : integrableExpSet h ν = Set.univ := by
    ext t
    simp only [Set.mem_univ, iff_true]
    refine Integrable.of_bound
      ((Real.measurable_exp.comp (hh.const_mul t))).aestronglyMeasurable
      (Real.exp (|t| * q)) (Filter.Eventually.of_forall fun b => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ?_
    calc t * h b ≤ |t * h b| := le_abs_self _
      _ = |t| * |h b| := abs_mul _ _
      _ ≤ |t| * q := mul_le_mul_of_nonneg_left (hq b) (abs_nonneg _)
  rw [huniv, interior_univ]
  exact Set.mem_univ _

omit [IsProbabilityMeasure ν] in
theorem moment_eq (k : ℕ) : ν[h ^ k] = ∫ b, h b ^ k ∂ν := by
  simp only [Pi.pow_apply]

theorem iteratedDeriv_iteratedDeriv_apply (f : ℝ → ℂ) (i k : ℕ) :
    iteratedDeriv i (iteratedDeriv k f) = iteratedDeriv (i + k) f := by
  rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
    Function.iterate_add]
  rfl

theorem contDiff_iteratedDeriv_all (f : ℝ → ℂ) (hf : ∀ k : ℕ, ContDiff ℝ k f) (k : ℕ) :
    ∀ j : ℕ, ContDiff ℝ j (iteratedDeriv k f) := by
  intro j
  rw [iteratedDeriv_eq_iterate]
  exact ContDiff.iterate_deriv' j k (by exact_mod_cast hf (j + k))

theorem taylorAt_iteratedDeriv (f : ℝ → ℂ) (k j : ℕ) (t : ℝ) :
    taylorAt (iteratedDeriv k f) j t = ∑ i ∈ range (j + 1),
      iteratedDeriv (k + i) f 0 * (((t ^ i / (Nat.factorial i : ℝ) : ℝ)) : ℂ) := by
  unfold taylorAt
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedDeriv_iteratedDeriv_apply, add_comm]

/-- The expectation of the degree-`j` Taylor polynomial of `f⁽ᵏ⁾` at `h`
is the sum of `f⁽ᵏ⁺ⁱ⁾(0) E h^i / i!` for `0 ≤ i ≤ j`. -/
theorem integral_taylor_moment {q : ℝ} (hh : Measurable h) (hq : ∀ b, |h b| ≤ q)
    (f : ℝ → ℂ) (k j : ℕ) :
    ∫ b, taylorAt (iteratedDeriv k f) j (h b) ∂ν = ∑ i ∈ range (j + 1),
      iteratedDeriv (k + i) f 0 *
        (((∫ b, h b ^ i ∂ν) / (Nat.factorial i : ℝ) : ℝ) : ℂ) := by
  simp_rw [taylorAt_iteratedDeriv]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_complex_ofReal, integral_div]
  · intro i _
    refine Integrable.const_mul ?_ _
    exact ((integrable_pow_of_bound hh hq i).div_const _).ofReal

theorem integral_mul_taylor_moment {q : ℝ} (hh : Measurable h) (hq : ∀ b, |h b| ≤ q)
    (f : ℝ → ℂ) (j : ℕ) :
    ∫ b, (h b : ℂ) * taylorAt f j (h b) ∂ν = ∑ i ∈ range (j + 1),
      iteratedDeriv i f 0 *
        (((∫ b, h b ^ (i + 1) ∂ν) / (Nat.factorial i : ℝ) : ℝ) : ℂ) := by
  have e : (fun b => (h b : ℂ) * taylorAt f j (h b)) = fun b => ∑ i ∈ range (j + 1),
      iteratedDeriv i f 0 * (((h b ^ (i + 1) / (Nat.factorial i : ℝ) : ℝ)) : ℂ) := by
    funext b
    unfold taylorAt
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    ring
  rw [e, integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_complex_ofReal, integral_div]
  · intro i _
    refine Integrable.const_mul ?_ _
    exact ((integrable_pow_of_bound hh hq (i + 1)).div_const _).ofReal

/-- The combinatorial core: the moment-cumulant recursion reorganizes the Taylor moments
into cumulant-weighted Taylor moments. -/
theorem moment_side_eq {q : ℝ} (hh : Measurable h) (hq : ∀ b, |h b| ≤ q)
    (f : ℝ → ℂ) (K : ℕ) :
    ∑ j ∈ range (K + 1), iteratedDeriv j f 0 *
        (((∫ b, h b ^ (j + 1) ∂ν) / (Nat.factorial j : ℝ) : ℝ) : ℂ) =
      ∑ k ∈ range (K + 1), ((CumulantRecursion.cumulant (k + 1) h ν / (Nat.factorial k : ℝ) : ℝ) : ℂ) *
        ∑ i ∈ range (K - k + 1), iteratedDeriv (k + i) f 0 *
          (((∫ b, h b ^ i ∂ν) / (Nat.factorial i : ℝ) : ℝ) : ℂ) := by
  have hint := zero_mem_interior_expSet (ν := ν) hh hq
  set F : ℕ → ℕ → ℂ := fun k i => iteratedDeriv (k + i) f 0 *
    (((CumulantRecursion.cumulant (k + 1) h ν / (Nat.factorial k : ℝ)) *
      ((∫ b, h b ^ i ∂ν) / (Nat.factorial i : ℝ)) : ℝ) : ℂ)
  have hL : ∀ j ∈ range (K + 1), iteratedDeriv j f 0 *
      (((∫ b, h b ^ (j + 1) ∂ν) / (Nat.factorial j : ℝ) : ℝ) : ℂ) =
        ∑ k ∈ range (j + 1), F k (j - k) := by
    intro j _
    have hrec := CumulantRecursion.moment_succ_eq_sum_cumulant_mul_moment (μ := ν) (X := h) hint j
    rw [moment_eq] at hrec
    simp_rw [moment_eq] at hrec
    rw [hrec, Finset.sum_div, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkj : k ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hk)
    simp only [F]
    rw [show k + (j - k) = j by omega]
    congr 1
    have hc : (j.choose k : ℝ) = (Nat.factorial j : ℝ) /
        ((Nat.factorial k : ℝ) * (Nat.factorial (j - k) : ℝ)) := by
      rw [Nat.cast_choose ℝ hkj]
    rw [hc]
    have h1 : ((Nat.factorial j : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have h2 : ((Nat.factorial k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have h3 : ((Nat.factorial (j - k) : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    push_cast
    field_simp
  rw [Finset.sum_congr rfl hL, Finset.sum_range_diag_flip]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkK : k ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [show K + 1 - k = K - k + 1 by omega, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [F]
  push_cast
  ring


end Scalar

section ProbHelpers

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- For a bounded strongly measurable complex variable on a probability
space, `E ‖d‖^j ≤ (E ‖d‖^N)^(j/N)` when `j ≤ N` and `N > 0`. -/
theorem moment_holder {d : Ω → ℂ} (hd : StronglyMeasurable d) (C : ℝ)
    (hC : ∀ ω, ‖d ω‖ ≤ C) {j N : ℕ} (hjN : j ≤ N) (hN : 0 < N) :
    ∫ ω, ‖d ω‖ ^ j ∂μ ≤ (∫ ω, ‖d ω‖ ^ N ∂μ) ^ ((j : ℝ) / N) := by
  have hint : ∀ k : ℕ, Integrable (fun ω => ‖d ω‖ ^ k) μ := fun k =>
    Integrable.of_bound (hd.norm.pow k).aestronglyMeasurable (C ^ k)
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hC ω) k)
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  set f : Ω → ℝ := fun ω => ‖d ω‖ ^ j
  set P : ℝ := (N : ℝ) / j
  have hP : 1 ≤ P := by
    rw [le_div_iff₀ (by exact_mod_cast hj)]; simpa using (Nat.cast_le.mpr hjN : (j : ℝ) ≤ N)
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω => by positivity
  have hcomp : ∀ ω, f ω ^ P = ‖d ω‖ ^ N := by
    intro ω
    simp only [f, P]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    rw [show (j : ℝ) * ((N : ℝ) / j) = N by field_simp]
    exact Real.rpow_natCast _ _
  have hJ := ConvexOn.map_integral_le (μ := μ) (f := f) (convexOn_rpow hP)
    (Real.continuous_rpow_const (by linarith)).continuousOn isClosed_Ici
    (Filter.Eventually.of_forall hf0) (hint j) (by
      refine (hint N).congr (Filter.Eventually.of_forall fun ω => ?_)
      simp only [Function.comp]
      exact (hcomp ω).symm)
  simp only [hcomp] at hJ
  have hI0 : 0 ≤ ∫ ω, f ω ∂μ := integral_nonneg hf0
  have h1 : (∫ ω, f ω ∂μ) = ((∫ ω, f ω ∂μ) ^ P) ^ ((j : ℝ) / N) := by
    rw [← Real.rpow_mul hI0, show P * ((j : ℝ) / N) = 1 by
      simp only [P]; field_simp, Real.rpow_one]
  calc ∫ ω, ‖d ω‖ ^ j ∂μ = ∫ ω, f ω ∂μ := rfl
    _ = ((∫ ω, f ω ∂μ) ^ P) ^ ((j : ℝ) / N) := h1
    _ ≤ (∫ ω, ‖d ω‖ ^ N ∂μ) ^ ((j : ℝ) / N) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hI0 _) hJ (by positivity)

end ProbHelpers

end AnisotropicLocalLaws.MomentHolder
