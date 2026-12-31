import AnisotropicLocalLaws.Probability.MomentCumulantRecursion
import AnisotropicLocalLaws.Probability.TaylorRemainder

/-! # Cumulant expansion from the moment recursion

`taylor_remainder_ae` bounds Taylor remainders by central and tail contributions.
`integrable_iteratedDeriv_comp` proves integrability of the derivative terms.
`expansion_core` and `expansion_centered` give cumulant expansions for any solution
of the moment–cumulant recursion, with a remainder controlled by absolute moments.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

namespace AnisotropicLocalLaws

open AnisotropicLocalLaws.MomentHolder

section Core
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-! ### Taylor's remainder along `ξ` -/

/-- Taylor's remainder along `ξ`: where `|ξ| ≤ s` the bound `M₁` of `g^{(j+1)}` on `[-s, s]` is
used, where `|ξ| > s` the bound `M₂` of `g^{(j+1)}` on `[-|ξ|, |ξ|]`. -/
theorem taylor_remainder_ae {ξ : Ω → ℝ} {g : ℝ → ℂ} {j : ℕ}
    (hg : ContDiff ℝ ((j + 1 : ℕ) : WithTop ℕ∞) g) {s M1 M2 : ℝ} (hM1n : 0 ≤ M1)
    (hM1 : ∀ t, |t| ≤ s → ‖iteratedDeriv (j + 1) g t‖ ≤ M1)
    (hM2 : ∀ᵐ ω ∂μ, s < |ξ ω| → ∀ t, |t| ≤ |ξ ω| → ‖iteratedDeriv (j + 1) g t‖ ≤ M2) :
    ∀ᵐ ω ∂μ, ‖g (ξ ω) - taylorAt g j (ξ ω)‖ ≤
      M1 * |ξ ω| ^ (j + 1) + M2 * tailPow s (j + 1) (ξ ω) := by
  filter_upwards [hM2] with ω hω
  rcases lt_or_ge s |ξ ω| with h | h
  · have h1 := taylor_remainder_of_contDiff j g hg |ξ ω| M2 (hω h) (ξ ω) le_rfl
    rw [tailPow_of_lt h]
    have h2 : 0 ≤ M1 * |ξ ω| ^ (j + 1) := mul_nonneg hM1n (pow_nonneg (abs_nonneg _) _)
    linarith
  · have h1 := taylor_remainder_of_contDiff j g hg |ξ ω| M1 (fun t ht => hM1 t (ht.trans h))
      (ξ ω) le_rfl
    rw [tailPow_of_le h, mul_zero, add_zero]
    exact h1

theorem abs_mul_dom_le {x r M1 M2 s : ℝ} {b b' : ℕ} (hb : b' = b + 1)
    (h : r ≤ M1 * |x| ^ b + M2 * tailPow s b x) :
    |x| * r ≤ M1 * |x| ^ b' + M2 * tailPow s b' x := by
  subst hb
  calc |x| * r ≤ |x| * (M1 * |x| ^ b + M2 * tailPow s b x) :=
        mul_le_mul_of_nonneg_left h (abs_nonneg x)
    _ = M1 * |x| ^ (b + 1) + M2 * (|x| * tailPow s b x) := by ring
    _ = M1 * |x| ^ (b + 1) + M2 * tailPow s (b + 1) x := by rw [abs_mul_tailPow]

theorem integrable_dom {ξ : Ω → ℝ} (hm : AEStronglyMeasurable ξ μ) (s M1 M2 : ℝ) {b : ℕ}
    (h : Integrable (fun ω => |ξ ω| ^ b) μ) :
    Integrable (fun ω => M1 * |ξ ω| ^ b + M2 * tailPow s b (ξ ω)) μ :=
  (h.const_mul M1).add ((integrable_tailPow hm s h).const_mul M2)

theorem integral_dom {ξ : Ω → ℝ} (hm : AEStronglyMeasurable ξ μ) (s M1 M2 : ℝ) {b : ℕ}
    (h : Integrable (fun ω => |ξ ω| ^ b) μ) :
    ∫ ω, (M1 * |ξ ω| ^ b + M2 * tailPow s b (ξ ω)) ∂μ =
      M1 * (∫ ω, |ξ ω| ^ b ∂μ) + M2 * ∫ ω, tailPow s b (ξ ω) ∂μ := by
  rw [integral_add (h.const_mul M1) ((integrable_tailPow hm s h).const_mul M2),
    integral_const_mul, integral_const_mul]

/-! ### Moments of the Taylor polynomial -/

theorem integrable_taylorAt [IsFiniteMeasure μ] {ξ : Ω → ℝ} (hm : AEStronglyMeasurable ξ μ)
    (g : ℝ → ℂ) {j K : ℕ} (hj : j ≤ K) (h : Integrable (fun ω => |ξ ω| ^ K) μ) :
    Integrable (fun ω => taylorAt g j (ξ ω)) μ := by
  unfold taylorAt
  refine integrable_finsetSum _ fun i hi => ?_
  have hi' : i ≤ K := (Nat.lt_succ_iff.mp (mem_range.mp hi)).trans hj
  exact Integrable.const_mul ((integrable_pow_of_le hm hi' h).div_const _).ofReal _

theorem integral_taylorAt [IsFiniteMeasure μ] {ξ : Ω → ℝ} (hm : AEStronglyMeasurable ξ μ)
    (f : ℝ → ℂ) (k : ℕ) {j K : ℕ} (hj : j ≤ K) (h : Integrable (fun ω => |ξ ω| ^ K) μ) :
    ∫ ω, taylorAt (iteratedDeriv k f) j (ξ ω) ∂μ = ∑ i ∈ range (j + 1),
      iteratedDeriv (k + i) f 0 * (((∫ ω, ξ ω ^ i ∂μ) / (i.factorial : ℝ) : ℝ) : ℂ) := by
  simp_rw [taylorAt_iteratedDeriv]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_complex_ofReal, integral_div]
  · intro i hi
    have hi' : i ≤ K := (Nat.lt_succ_iff.mp (mem_range.mp hi)).trans hj
    exact Integrable.const_mul ((integrable_pow_of_le hm hi' h).div_const _).ofReal _

theorem mul_taylorAt_eq (g : ℝ → ℂ) (j : ℕ) (x : ℝ) :
    (x : ℂ) * taylorAt g j x = ∑ i ∈ range (j + 1),
      iteratedDeriv i g 0 * (((x ^ (i + 1) / (i.factorial : ℝ) : ℝ)) : ℂ) := by
  unfold taylorAt
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

theorem integrable_mul_taylorAt [IsFiniteMeasure μ] {ξ : Ω → ℝ} (hm : AEStronglyMeasurable ξ μ)
    (g : ℝ → ℂ) {j K : ℕ} (hj : j + 1 ≤ K) (h : Integrable (fun ω => |ξ ω| ^ K) μ) :
    Integrable (fun ω => (ξ ω : ℂ) * taylorAt g j (ξ ω)) μ := by
  simp_rw [mul_taylorAt_eq]
  refine integrable_finsetSum _ fun i hi => ?_
  have hi' : i + 1 ≤ K := (Nat.succ_le_succ (Nat.lt_succ_iff.mp (mem_range.mp hi))).trans hj
  exact Integrable.const_mul ((integrable_pow_of_le hm hi' h).div_const _).ofReal _

theorem integral_mul_taylorAt [IsFiniteMeasure μ] {ξ : Ω → ℝ} (hm : AEStronglyMeasurable ξ μ)
    (g : ℝ → ℂ) {j K : ℕ} (hj : j + 1 ≤ K) (h : Integrable (fun ω => |ξ ω| ^ K) μ) :
    ∫ ω, (ξ ω : ℂ) * taylorAt g j (ξ ω) ∂μ = ∑ i ∈ range (j + 1),
      iteratedDeriv i g 0 * (((∫ ω, ξ ω ^ (i + 1) ∂μ) / (i.factorial : ℝ) : ℝ) : ℂ) := by
  simp_rw [mul_taylorAt_eq]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_complex_ofReal, integral_div]
  · intro i hi
    have hi' : i + 1 ≤ K := (Nat.succ_le_succ (Nat.lt_succ_iff.mp (mem_range.mp hi))).trans hj
    exact Integrable.const_mul ((integrable_pow_of_le hm hi' h).div_const _).ofReal _

/-! ### Integrability of `g(ξ)` and `ξ g(ξ)` -/

theorem integrable_comp_of_taylor [IsFiniteMeasure μ] {ξ : Ω → ℝ}
    (hm : AEStronglyMeasurable ξ μ) {g : ℝ → ℂ} (hg : Continuous g) {j : ℕ}
    (hint : Integrable (fun ω => |ξ ω| ^ (j + 1)) μ) {s M1 M2 : ℝ}
    (hrem : ∀ᵐ ω ∂μ, ‖g (ξ ω) - taylorAt g j (ξ ω)‖ ≤
      M1 * |ξ ω| ^ (j + 1) + M2 * tailPow s (j + 1) (ξ ω)) :
    Integrable (fun ω => g (ξ ω)) μ := by
  have hT := integrable_taylorAt hm g (Nat.le_succ j) hint
  have hB : Integrable (fun ω => ‖taylorAt g j (ξ ω)‖ +
      (M1 * |ξ ω| ^ (j + 1) + M2 * tailPow s (j + 1) (ξ ω))) μ :=
    hT.norm.add (integrable_dom hm s M1 M2 hint)
  refine Integrable.mono' hB (hg.comp_aestronglyMeasurable hm) ?_
  filter_upwards [hrem] with ω hω
  calc ‖g (ξ ω)‖ = ‖taylorAt g j (ξ ω) + (g (ξ ω) - taylorAt g j (ξ ω))‖ := by
        rw [add_sub_cancel]
    _ ≤ ‖taylorAt g j (ξ ω)‖ + ‖g (ξ ω) - taylorAt g j (ξ ω)‖ := norm_add_le _ _
    _ ≤ ‖taylorAt g j (ξ ω)‖ +
          (M1 * |ξ ω| ^ (j + 1) + M2 * tailPow s (j + 1) (ξ ω)) := by linarith

theorem integrable_mul_comp_of_taylor [IsFiniteMeasure μ] {ξ : Ω → ℝ}
    (hm : AEStronglyMeasurable ξ μ) {g : ℝ → ℂ} (hg : Continuous g) {j : ℕ}
    (hint : Integrable (fun ω => |ξ ω| ^ (j + 2)) μ) {s M1 M2 : ℝ}
    (hrem : ∀ᵐ ω ∂μ, ‖g (ξ ω) - taylorAt g j (ξ ω)‖ ≤
      M1 * |ξ ω| ^ (j + 1) + M2 * tailPow s (j + 1) (ξ ω)) :
    Integrable (fun ω => (ξ ω : ℂ) * g (ξ ω)) μ := by
  have hT := integrable_mul_taylorAt hm g (Nat.le_succ (j + 1)) hint
  have hB : Integrable (fun ω => ‖(ξ ω : ℂ) * taylorAt g j (ξ ω)‖ +
      (M1 * |ξ ω| ^ (j + 2) + M2 * tailPow s (j + 2) (ξ ω))) μ :=
    hT.norm.add (integrable_dom hm s M1 M2 hint)
  refine Integrable.mono' hB
    ((Complex.continuous_ofReal.mul hg).comp_aestronglyMeasurable hm) ?_
  filter_upwards [hrem] with ω hω
  have h1 : ‖(ξ ω : ℂ) * (g (ξ ω) - taylorAt g j (ξ ω))‖ ≤
      M1 * |ξ ω| ^ (j + 2) + M2 * tailPow s (j + 2) (ξ ω) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact abs_mul_dom_le rfl hω
  calc ‖(ξ ω : ℂ) * g (ξ ω)‖
      = ‖(ξ ω : ℂ) * taylorAt g j (ξ ω) + (ξ ω : ℂ) * (g (ξ ω) - taylorAt g j (ξ ω))‖ := by
        congr 1; ring
    _ ≤ ‖(ξ ω : ℂ) * taylorAt g j (ξ ω)‖ + ‖(ξ ω : ℂ) * (g (ξ ω) - taylorAt g j (ξ ω))‖ :=
        norm_add_le _ _
    _ ≤ ‖(ξ ω : ℂ) * taylorAt g j (ξ ω)‖ +
          (M1 * |ξ ω| ^ (j + 2) + M2 * tailPow s (j + 2) (ξ ω)) := by linarith

/-! ### The derivatives of `f` -/

theorem contDiff_iteratedDeriv_of_le {f : ℝ → ℂ} {l k : ℕ}
    (hf : ContDiff ℝ ((l + 1 : ℕ) : WithTop ℕ∞) f) (hk : k ≤ l) :
    ContDiff ℝ ((l - k + 1 : ℕ) : WithTop ℕ∞) (iteratedDeriv k f) := by
  rw [iteratedDeriv_eq_iterate]
  refine ContDiff.iterate_deriv' (l - k + 1) k ?_
  have e : l - k + 1 + k = l + 1 := by omega
  rw [e]
  exact hf

theorem iteratedDeriv_top_of_le (f : ℝ → ℂ) {l k : ℕ} (hk : k ≤ l) :
    iteratedDeriv (l - k + 1) (iteratedDeriv k f) = iteratedDeriv (l + 1) f := by
  rw [iteratedDeriv_iteratedDeriv_apply, show l - k + 1 + k = l + 1 by omega]

/-- Taylor's remainder of `f^{(k)}` at order `ℓ - k`, along `ξ`. -/
theorem iteratedDeriv_remainder_ae {ξ : Ω → ℝ} {f : ℝ → ℂ} {l k : ℕ}
    (hf : ContDiff ℝ ((l + 1 : ℕ) : WithTop ℕ∞) f) (hk : k ≤ l) {s M1 M2 : ℝ} (hM1n : 0 ≤ M1)
    (hM1 : ∀ t, |t| ≤ s → ‖iteratedDeriv (l + 1) f t‖ ≤ M1)
    (hM2 : ∀ᵐ ω ∂μ, s < |ξ ω| → ∀ t, |t| ≤ |ξ ω| → ‖iteratedDeriv (l + 1) f t‖ ≤ M2) :
    ∀ᵐ ω ∂μ, ‖iteratedDeriv k f (ξ ω) - taylorAt (iteratedDeriv k f) (l - k) (ξ ω)‖ ≤
      M1 * |ξ ω| ^ (l - k + 1) + M2 * tailPow s (l - k + 1) (ξ ω) := by
  refine taylor_remainder_ae (contDiff_iteratedDeriv_of_le hf hk) hM1n ?_ ?_
  · rw [iteratedDeriv_top_of_le f hk]
    exact hM1
  · rw [iteratedDeriv_top_of_le f hk]
    exact hM2

/-- `E f^{(k)}(ξ)` exists for `k ≤ ℓ`. -/
theorem integrable_iteratedDeriv_comp [IsFiniteMeasure μ] {ξ : Ω → ℝ}
    (hm : AEStronglyMeasurable ξ μ) {l : ℕ} (hint : Integrable (fun ω => |ξ ω| ^ (l + 2)) μ)
    {f : ℝ → ℂ} (hf : ContDiff ℝ ((l + 1 : ℕ) : WithTop ℕ∞) f) {k : ℕ} (hk : k ≤ l)
    {s M1 M2 : ℝ} (hM1n : 0 ≤ M1)
    (hM1 : ∀ t, |t| ≤ s → ‖iteratedDeriv (l + 1) f t‖ ≤ M1)
    (hM2 : ∀ᵐ ω ∂μ, s < |ξ ω| → ∀ t, |t| ≤ |ξ ω| → ‖iteratedDeriv (l + 1) f t‖ ≤ M2) :
    Integrable (fun ω => iteratedDeriv k f (ξ ω)) μ :=
  integrable_comp_of_taylor hm (contDiff_iteratedDeriv_of_le hf hk).continuous
    (integrable_abs_pow_of_le hm (by omega) hint) (iteratedDeriv_remainder_ae hf hk hM1n hM1 hM2)

/-- `E[ξ f(ξ)]` exists. -/
theorem integrable_mul_comp [IsFiniteMeasure μ] {ξ : Ω → ℝ}
    (hm : AEStronglyMeasurable ξ μ) {l : ℕ} (hint : Integrable (fun ω => |ξ ω| ^ (l + 2)) μ)
    {f : ℝ → ℂ} (hf : ContDiff ℝ ((l + 1 : ℕ) : WithTop ℕ∞) f) {s M1 M2 : ℝ} (hM1n : 0 ≤ M1)
    (hM1 : ∀ t, |t| ≤ s → ‖iteratedDeriv (l + 1) f t‖ ≤ M1)
    (hM2 : ∀ᵐ ω ∂μ, s < |ξ ω| → ∀ t, |t| ≤ |ξ ω| → ‖iteratedDeriv (l + 1) f t‖ ≤ M2) :
    Integrable (fun ω => (ξ ω : ℂ) * f (ξ ω)) μ :=
  integrable_mul_comp_of_taylor hm hf.continuous hint (taylor_remainder_ae hf hM1n hM1 hM2)

/-! ### The arithmetic of the remainder -/

theorem sum_sub_aux (n : ℕ) (a J R : ℕ → ℂ) (R0 : ℂ) :
    (∑ k ∈ range n, a k * (J k - R k)) + R0 - ∑ k ∈ range n, a k * J k =
      R0 - ∑ k ∈ range n, a k * R k := by
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

/-- The remainder `R₀ - Σ_{k ≤ ℓ} c_{k+1}/k! R_k` is at most `(ℓ+2)² 2^{ℓ+1}` times
`A_{ℓ+2} M₁ + T_{ℓ+2} M₂`, given the bounds of the single terms. -/
theorem remainder_arith {l : ℕ} {A T : ℕ → ℝ} {M1 M2 : ℝ} {R0 : ℂ} {c R : ℕ → ℂ}
    (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2) (hA0 : ∀ r, 0 ≤ A r) (hT0 : ∀ r, 0 ≤ T r)
    (hAA : ∀ k, k ≤ l → A (k + 1) * A (l - k + 1) ≤ A (l + 2))
    (hAT : ∀ k, k ≤ l → A (k + 1) * T (l - k + 1) ≤ 2 * T (l + 2))
    (hR0 : ‖R0‖ ≤ M1 * A (l + 2) + M2 * T (l + 2))
    (hR : ∀ k, k ≤ l → ‖R k‖ ≤ M1 * A (l - k + 1) + M2 * T (l - k + 1))
    (hc : ∀ k, k ≤ l → ‖c (k + 1)‖ ≤ ((k + 1).factorial : ℝ) * 2 ^ k * A (k + 1)) :
    ‖R0 - ∑ k ∈ range (l + 1), c (k + 1) / (k.factorial : ℂ) * R k‖ ≤
      PowerCounting.hkrConst l * (A (l + 2) * M1 + T (l + 2) * M2) := by
  have hX := mul_nonneg hM1 (hA0 (l + 2))
  have hY := mul_nonneg hM2 (hT0 (l + 2))
  have hW : 0 ≤ M1 * A (l + 2) + 2 * (M2 * T (l + 2)) := by linarith
  have hterm : ∀ k ∈ range (l + 1), ‖c (k + 1) / (k.factorial : ℂ) * R k‖ ≤
      ((l : ℝ) + 1) * 2 ^ k * (M1 * A (l + 2) + 2 * (M2 * T (l + 2))) := by
    intro k hk
    have hkl : k ≤ l := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hfac : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have h2 : (0 : ℝ) ≤ 2 ^ k := by positivity
    have hc1 : ‖c (k + 1) / (k.factorial : ℂ)‖ ≤ ((k : ℝ) + 1) * 2 ^ k * A (k + 1) := by
      rw [norm_div, Complex.norm_natCast, div_le_iff₀ hfac]
      calc ‖c (k + 1)‖ ≤ ((k + 1).factorial : ℝ) * 2 ^ k * A (k + 1) := hc k hkl
        _ = ((k : ℝ) + 1) * 2 ^ k * A (k + 1) * (k.factorial : ℝ) := by
            rw [Nat.factorial_succ]
            push_cast
            ring
    have hk0 : (0 : ℝ) ≤ ((k : ℝ) + 1) * 2 ^ k := by positivity
    have hkl' : ((k : ℝ) + 1) ≤ (l : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hkl
    calc ‖c (k + 1) / (k.factorial : ℂ) * R k‖
        = ‖c (k + 1) / (k.factorial : ℂ)‖ * ‖R k‖ := norm_mul _ _
      _ ≤ (((k : ℝ) + 1) * 2 ^ k * A (k + 1)) *
            (M1 * A (l - k + 1) + M2 * T (l - k + 1)) :=
          mul_le_mul hc1 (hR k hkl) (norm_nonneg _) (mul_nonneg hk0 (hA0 _))
      _ = ((k : ℝ) + 1) * 2 ^ k * (M1 * (A (k + 1) * A (l - k + 1)) +
            M2 * (A (k + 1) * T (l - k + 1))) := by ring
      _ ≤ ((k : ℝ) + 1) * 2 ^ k * (M1 * A (l + 2) + M2 * (2 * T (l + 2))) :=
          mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (hAA k hkl) hM1)
            (mul_le_mul_of_nonneg_left (hAT k hkl) hM2)) hk0
      _ = ((k : ℝ) + 1) * 2 ^ k * (M1 * A (l + 2) + 2 * (M2 * T (l + 2))) := by ring
      _ ≤ ((l : ℝ) + 1) * 2 ^ k * (M1 * A (l + 2) + 2 * (M2 * T (l + 2))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkl' h2) hW
  have hsum : ‖∑ k ∈ range (l + 1), c (k + 1) / (k.factorial : ℂ) * R k‖ ≤
      ((l : ℝ) + 1) * (2 ^ (l + 1) - 1) * (M1 * A (l + 2) + 2 * (M2 * T (l + 2))) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans_eq ?_)
    rw [← Finset.sum_mul, ← Finset.mul_sum, ScalarExpansion.sum_two_powers]
  have hP : (1 : ℝ) ≤ 2 ^ (l + 1) := one_le_pow₀ (by norm_num)
  have h1 : 0 ≤ (M1 * A (l + 2)) * ((2 : ℝ) ^ (l + 1) * ((l : ℝ) ^ 2 + 3 * l + 3) + l) :=
    mul_nonneg hX (by positivity)
  have h2 : 0 ≤ (M2 * T (l + 2)) *
      ((2 : ℝ) ^ (l + 1) * ((l : ℝ) ^ 2 + 2 * l + 2) + 2 * l + 1) :=
    mul_nonneg hY (by positivity)
  refine (norm_sub_le _ _).trans ((add_le_add hR0 hsum).trans ?_)
  unfold PowerCounting.hkrConst
  nlinarith [h1, h2]

/-! ### The expansion -/

/-- **The cumulant expansion for a solution of the moment-cumulant recursion.** `ξ` is a real
variable with `E|ξ|^{ℓ+2} < ∞` (not necessarily centred), `c` solves the recursion of its moments up
to order `ℓ+1`, `f` is of class `C^{ℓ+1}`, `‖f^{(ℓ+1)}‖ ≤ M₁` on `[-s, s]` and `‖f^{(ℓ+1)}‖ ≤ M₂`
on `[-|ξ|, |ξ|]` almost surely where `|ξ| > s`. The sum starts at `k = 0`. -/
theorem expansion_core [IsProbabilityMeasure μ] {ξ : Ω → ℝ} (hm : AEStronglyMeasurable ξ μ)
    (l : ℕ) (hint : Integrable (fun ω => |ξ ω| ^ (l + 2)) μ) {c : ℕ → ℂ}
    (hc : MomCumRec (fun r => ∫ ω, ξ ω ^ r ∂μ) c (l + 1)) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ((l + 1 : ℕ) : WithTop ℕ∞) f) {s M1 M2 : ℝ} (hM1n : 0 ≤ M1) (hM2n : 0 ≤ M2)
    (hM1 : ∀ t, |t| ≤ s → ‖iteratedDeriv (l + 1) f t‖ ≤ M1)
    (hM2 : ∀ᵐ ω ∂μ, s < |ξ ω| → ∀ t, |t| ≤ |ξ ω| → ‖iteratedDeriv (l + 1) f t‖ ≤ M2) :
    ‖(∫ ω, (ξ ω : ℂ) * f (ξ ω) ∂μ) - ∑ k ∈ range (l + 1),
        c (k + 1) / (k.factorial : ℂ) * ∫ ω, iteratedDeriv k f (ξ ω) ∂μ‖ ≤
      PowerCounting.hkrConst l * ((∫ ω, |ξ ω| ^ (l + 2) ∂μ) * M1 +
        (∫ ω, tailPow s (l + 2) (ξ ω) ∂μ) * M2) := by
  have hAint : ∀ r, r ≤ l + 2 → Integrable (fun ω => |ξ ω| ^ r) μ := fun r hr =>
    integrable_abs_pow_of_le hm hr hint
  have hrem0 : ∀ᵐ ω ∂μ, ‖f (ξ ω) - taylorAt f l (ξ ω)‖ ≤
      M1 * |ξ ω| ^ (l + 1) + M2 * tailPow s (l + 1) (ξ ω) :=
    taylor_remainder_ae hf hM1n hM1 hM2
  have hrem := fun (k : ℕ) (hk : k ≤ l) =>
    iteratedDeriv_remainder_ae (μ := μ) (ξ := ξ) hf hk hM1n hM1 hM2
  have hgint := fun (k : ℕ) (hk : k ≤ l) =>
    integrable_iteratedDeriv_comp hm hint hf hk hM1n hM1 hM2
  have hTint : ∀ k, k ≤ l →
      Integrable (fun ω => taylorAt (iteratedDeriv k f) (l - k) (ξ ω)) μ := fun k _ =>
    integrable_taylorAt hm _ (by omega : l - k ≤ l + 2) hint
  have hPint : Integrable (fun ω => (ξ ω : ℂ) * taylorAt f l (ξ ω)) μ :=
    integrable_mul_taylorAt hm f (Nat.le_succ (l + 1)) hint
  have hFint : Integrable (fun ω => (ξ ω : ℂ) * f (ξ ω)) μ :=
    integrable_mul_comp hm hint hf hM1n hM1 hM2
  have hRint : Integrable (fun ω => (ξ ω : ℂ) * (f (ξ ω) - taylorAt f l (ξ ω))) μ := by
    have e : (fun ω => (ξ ω : ℂ) * (f (ξ ω) - taylorAt f l (ξ ω))) =
        fun ω => (ξ ω : ℂ) * f (ξ ω) - (ξ ω : ℂ) * taylorAt f l (ξ ω) := by
      funext ω
      ring
    rw [e]
    exact hFint.sub hPint
  -- `E[ξ f(ξ)]` is the Taylor part plus the remainder
  have hsplit0 : ∫ ω, (ξ ω : ℂ) * f (ξ ω) ∂μ =
      (∫ ω, (ξ ω : ℂ) * taylorAt f l (ξ ω) ∂μ) +
        ∫ ω, (ξ ω : ℂ) * (f (ξ ω) - taylorAt f l (ξ ω)) ∂μ := by
    have e : (fun ω => (ξ ω : ℂ) * f (ξ ω)) = fun ω => (ξ ω : ℂ) * taylorAt f l (ξ ω) +
        (ξ ω : ℂ) * (f (ξ ω) - taylorAt f l (ξ ω)) := by
      funext ω
      ring
    rw [e, integral_add hPint hRint]
  -- the Taylor part, by the recursion
  have hP : ∫ ω, (ξ ω : ℂ) * taylorAt f l (ξ ω) ∂μ = ∑ k ∈ range (l + 1),
      c (k + 1) / (k.factorial : ℂ) * ((∫ ω, iteratedDeriv k f (ξ ω) ∂μ) -
        ∫ ω, (iteratedDeriv k f (ξ ω) - taylorAt (iteratedDeriv k f) (l - k) (ξ ω)) ∂μ) := by
    rw [integral_mul_taylorAt hm f (Nat.le_succ (l + 1)) hint]
    refine (hc.moment_side (fun j => iteratedDeriv j f 0)).trans ?_
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkl : k ≤ l := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [← integral_taylorAt hm f k (by omega : l - k ≤ l + 2) hint,
      integral_sub (hgint k hkl) (hTint k hkl), sub_sub_cancel]
  have hid : (∫ ω, (ξ ω : ℂ) * f (ξ ω) ∂μ) - ∑ k ∈ range (l + 1),
        c (k + 1) / (k.factorial : ℂ) * ∫ ω, iteratedDeriv k f (ξ ω) ∂μ =
      (∫ ω, (ξ ω : ℂ) * (f (ξ ω) - taylorAt f l (ξ ω)) ∂μ) - ∑ k ∈ range (l + 1),
        c (k + 1) / (k.factorial : ℂ) *
          ∫ ω, (iteratedDeriv k f (ξ ω) - taylorAt (iteratedDeriv k f) (l - k) (ξ ω)) ∂μ := by
    rw [hsplit0, hP]
    exact sum_sub_aux (l + 1) (fun k => c (k + 1) / (k.factorial : ℂ))
      (fun k => ∫ ω, iteratedDeriv k f (ξ ω) ∂μ)
      (fun k => ∫ ω, (iteratedDeriv k f (ξ ω) - taylorAt (iteratedDeriv k f) (l - k) (ξ ω)) ∂μ) _
  rw [hid]
  -- the bounds of the single terms
  have hR0 : ‖∫ ω, (ξ ω : ℂ) * (f (ξ ω) - taylorAt f l (ξ ω)) ∂μ‖ ≤
      M1 * (∫ ω, |ξ ω| ^ (l + 2) ∂μ) + M2 * ∫ ω, tailPow s (l + 2) (ξ ω) ∂μ := by
    rw [← integral_dom hm s M1 M2 hint]
    refine norm_integral_le_of_norm_le (integrable_dom hm s M1 M2 hint) ?_
    filter_upwards [hrem0] with ω hω
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact abs_mul_dom_le rfl hω
  have hRk : ∀ k, k ≤ l → ‖∫ ω, (iteratedDeriv k f (ξ ω) -
        taylorAt (iteratedDeriv k f) (l - k) (ξ ω)) ∂μ‖ ≤
      M1 * (∫ ω, |ξ ω| ^ (l - k + 1) ∂μ) + M2 * ∫ ω, tailPow s (l - k + 1) (ξ ω) ∂μ := by
    intro k hk
    have hi := hAint (l - k + 1) (by omega)
    rw [← integral_dom hm s M1 M2 hi]
    exact norm_integral_le_of_norm_le (integrable_dom hm s M1 M2 hi) (hrem k hk)
  have hcb : ∀ k, k ≤ l →
      ‖c (k + 1)‖ ≤ ((k + 1).factorial : ℝ) * 2 ^ k * ∫ ω, |ξ ω| ^ (k + 1) ∂μ := by
    intro k hk
    exact hc.norm_le (Am := fun r => ∫ ω, |ξ ω| ^ r ∂μ) (by simp)
      (fun r _ => abs_integral_pow_le ξ r)
      (fun r => integral_nonneg fun ω => pow_nonneg (abs_nonneg _) r)
      (fun a b hab => abs_moment_mul_le hm a b (hAint (a + b) (by omega))) k
      (Nat.lt_succ_of_le hk)
  have hAA : ∀ k, k ≤ l → (∫ ω, |ξ ω| ^ (k + 1) ∂μ) * (∫ ω, |ξ ω| ^ (l - k + 1) ∂μ) ≤
      ∫ ω, |ξ ω| ^ (l + 2) ∂μ := by
    intro k hk
    have e : k + 1 + (l - k + 1) = l + 2 := by omega
    have h := abs_moment_mul_le hm (k + 1) (l - k + 1) (by rw [e]; exact hint)
    rwa [e] at h
  have hAT : ∀ k, k ≤ l →
      (∫ ω, |ξ ω| ^ (k + 1) ∂μ) * (∫ ω, tailPow s (l - k + 1) (ξ ω) ∂μ) ≤
        2 * ∫ ω, tailPow s (l + 2) (ξ ω) ∂μ := by
    intro k hk
    have e : k + 1 + (l - k + 1) = l + 2 := by omega
    have h := abs_moment_mul_tail_le hm s (k + 1) (l - k + 1) (by rw [e]; exact hint)
    rwa [e] at h
  exact remainder_arith (A := fun r => ∫ ω, |ξ ω| ^ r ∂μ)
    (T := fun r => ∫ ω, tailPow s r (ξ ω) ∂μ)
    (R := fun k => ∫ ω, (iteratedDeriv k f (ξ ω) -
      taylorAt (iteratedDeriv k f) (l - k) (ξ ω)) ∂μ) hM1n hM2n
    (fun r => integral_nonneg fun ω => pow_nonneg (abs_nonneg _) r)
    (fun r => integral_nonneg fun ω => tailPow_nonneg s r _) hAA hAT hR0 hRk hcb

/-- **The cumulant expansion for a solution of the recursion, centred variable.** As
`expansion_core`, with `E ξ = 0`; then `c_1 = 0` and the sum starts at `k = 1`. Here `s ≥ 0`, and
no sign is asked of `M₁`, `M₂`. The second remainder term is written with the indicator of
`{|ξ| > s}`. -/
theorem expansion_centered [IsProbabilityMeasure μ] {ξ : Ω → ℝ} (hm : AEStronglyMeasurable ξ μ)
    (l : ℕ) (hint : Integrable (fun ω => |ξ ω| ^ (l + 2)) μ) (hmean : ∫ ω, ξ ω ∂μ = 0)
    {c : ℕ → ℂ} (hc : MomCumRec (fun r => ∫ ω, ξ ω ^ r ∂μ) c (l + 1)) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ((l + 1 : ℕ) : WithTop ℕ∞) f) {s M1 M2 : ℝ} (hs : 0 ≤ s)
    (hM1 : ∀ t, |t| ≤ s → ‖iteratedDeriv (l + 1) f t‖ ≤ M1)
    (hM2 : ∀ᵐ ω ∂μ, s < |ξ ω| → ∀ t, |t| ≤ |ξ ω| → ‖iteratedDeriv (l + 1) f t‖ ≤ M2) :
    ‖(∫ ω, (ξ ω : ℂ) * f (ξ ω) ∂μ) - ∑ k ∈ Finset.Icc 1 l,
        c (k + 1) / (k.factorial : ℂ) * ∫ ω, iteratedDeriv k f (ξ ω) ∂μ‖ ≤
      PowerCounting.hkrConst l * ((∫ ω, |ξ ω| ^ (l + 2) ∂μ) * M1 +
        (∫ ω, {ω | s < |ξ ω|}.indicator (fun ω => |ξ ω| ^ (l + 2)) ω ∂μ) * M2) := by
  have hM1n : 0 ≤ M1 := (norm_nonneg _).trans (hM1 0 (by rwa [abs_zero]))
  have hind : (∫ ω, {ω | s < |ξ ω|}.indicator (fun ω => |ξ ω| ^ (l + 2)) ω ∂μ) =
      ∫ ω, tailPow s (l + 2) (ξ ω) ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun ω => indicator_abs_pow ξ s (l + 2) ω)
  have hc1 : c 1 = 0 := by
    have h1 := hc.one (by simp) (Nat.succ_le_succ (Nat.zero_le l))
    simpa [hmean] using h1
  have hr : range (l + 1) = insert 0 (Finset.Icc 1 l) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hsum : ∑ k ∈ range (l + 1), c (k + 1) / (k.factorial : ℂ) *
        ∫ ω, iteratedDeriv k f (ξ ω) ∂μ =
      ∑ k ∈ Finset.Icc 1 l, c (k + 1) / (k.factorial : ℂ) *
        ∫ ω, iteratedDeriv k f (ξ ω) ∂μ := by
    rw [hr, Finset.sum_insert (by simp), show 0 + 1 = 1 by rfl, hc1, zero_div, zero_mul,
      zero_add]
  rw [hind, ← hsum]
  rcases le_or_gt 0 M2 with hM2n | hM2n
  · exact expansion_core hm l hint hc hf hM1n hM2n hM1 hM2
  · -- `M₂ < 0`: then `|ξ| ≤ s` almost surely
    have hno : ∀ᵐ ω ∂μ, ¬ s < |ξ ω| := by
      filter_upwards [hM2] with ω hω hsω
      have := (norm_nonneg _).trans (hω hsω 0 (by rw [abs_zero]; exact abs_nonneg _))
      linarith
    have hT0 : ∫ ω, tailPow s (l + 2) (ξ ω) ∂μ = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hno] with ω hω
      exact tailPow_of_le (not_lt.mp hω) (l + 2)
    have h := expansion_core hm l hint hc hf hM1n le_rfl hM1
      (M2 := 0) (by filter_upwards [hno] with ω hω hsω using absurd hsω hω)
    rw [hT0] at h ⊢
    simpa using h

end Core

end AnisotropicLocalLaws
