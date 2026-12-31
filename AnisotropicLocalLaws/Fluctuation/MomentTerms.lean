import AnisotropicLocalLaws.Fluctuation.SignedMomentRecursion

/-! # Bounds on the terms of a moment expansion

`indicator_holder` bounds a moment restricted to an event by Hölder’s inequality.
`first_order_sum_le` bounds the initial term plus the first cumulant term after cancellation.
`expectation_mul_pow_sharp` controls an expected product by stochastic and moment scales.
`StepData2.terms_iii` makes the total remainder arbitrarily small in size.
-/

open MeasureTheory Filter Finset
open scoped BigOperators

namespace AnisotropicLocalLaws

section One
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Hölder's inequality for an event**, exponents `e` and `e/(e-1)`:
`E[1_S Y^{2e-2}] ≤ P(S)^{1/e} (E Y^{2e})^{(2e-2)/(2e)}` for a bounded measurable `Y ≥ 0` and
`e ≥ 1`. -/
theorem indicator_holder [IsProbabilityMeasure μ] {Y : Ω → ℝ} {c : ℝ} (hY0 : ∀ ω, 0 ≤ Y ω)
    (hYc : ∀ ω, Y ω ≤ c) (hYm : AEStronglyMeasurable Y μ) {S : Set Ω}
    (hS : NullMeasurableSet S μ) {e : ℕ} (he : 1 ≤ e) :
    ∫ ω, S.indicator (fun _ => (1 : ℝ)) ω * Y ω ^ (2 * e - 2) ∂μ ≤
      μ.real S ^ ((e : ℝ)⁻¹) * momR μ Y e ^ (2 * e - 2) := by
  rcases Nat.lt_or_ge e 2 with h1 | he2
  · have e1 : e = 1 := by omega
    subst e1
    simp only [Nat.sub_self, pow_zero, mul_one, Nat.cast_one, inv_one, Real.rpow_one]
    rw [integral_indicator₀ hS, setIntegral_const, smul_eq_mul, mul_one]
  have heR : (2 : ℝ) ≤ e := by exact_mod_cast he2
  have he0 : (e : ℝ) ≠ 0 := by linarith
  have he1 : (e : ℝ) - 1 ≠ 0 := by linarith
  have hPQ : (e : ℝ).HolderConjugate ((e : ℝ) / ((e : ℝ) - 1)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨by linarith, ?_⟩
    have h := inv_mul_cancel₀ he0
    rw [inv_div, div_eq_mul_inv]
    linear_combination h
  have hi0 : ∀ ω, 0 ≤ S.indicator (fun _ => (1 : ℝ)) ω := fun ω =>
    Set.indicator_nonneg (fun _ _ => zero_le_one) ω
  have hf0 : 0 ≤ᵐ[μ] fun ω => S.indicator (fun _ => (1 : ℝ)) ω := Eventually.of_forall hi0
  have hg0 : 0 ≤ᵐ[μ] fun ω => Y ω ^ (2 * e - 2) :=
    Eventually.of_forall fun ω => pow_nonneg (hY0 ω) _
  have hfm : MemLp (fun ω => S.indicator (fun _ => (1 : ℝ)) ω) (ENNReal.ofReal (e : ℝ)) μ :=
    MemLp.of_bound ((integrable_const (1 : ℝ)).indicator₀ hS).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => by by_cases h : ω ∈ S <;> simp [h])
  have hgm : MemLp (fun ω => Y ω ^ (2 * e - 2))
      (ENNReal.ofReal ((e : ℝ) / ((e : ℝ) - 1))) μ :=
    MemLp.of_bound (hYm.pow _) (c ^ (2 * e - 2)) (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hY0 ω) _)]
      exact pow_le_pow_left₀ (hY0 ω) (hYc ω) _)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hPQ hf0 hg0 hfm hgm
  have hf : ∀ ω, (S.indicator (fun _ => (1 : ℝ)) ω) ^ (e : ℝ) =
      S.indicator (fun _ => (1 : ℝ)) ω := fun ω => by
    by_cases hω : ω ∈ S
    · rw [Set.indicator_of_mem hω, Real.one_rpow]
    · rw [Set.indicator_of_notMem hω, Real.zero_rpow he0]
  have hcast : ((2 * e - 2 : ℕ) : ℝ) = 2 * ((e : ℝ) - 1) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hg : ∀ ω, (Y ω ^ (2 * e - 2)) ^ ((e : ℝ) / ((e : ℝ) - 1)) = Y ω ^ (2 * e) := fun ω => by
    rw [← Real.rpow_natCast (Y ω) (2 * e - 2), ← Real.rpow_mul (hY0 ω),
      ← Real.rpow_natCast (Y ω) (2 * e)]
    congr 1
    rw [hcast, Nat.cast_mul, Nat.cast_ofNat, mul_assoc, ← mul_div_assoc,
      mul_div_cancel_left₀ _ he1]
  simp only [hf, hg] at h
  rw [integral_indicator₀ hS, setIntegral_const, smul_eq_mul, mul_one] at h
  have hI : 0 ≤ ∫ ω, Y ω ^ (2 * e) ∂μ := integral_nonneg fun ω => pow_nonneg (hY0 ω) _
  have hm : momR μ Y e ^ (2 * e - 2) =
      (∫ ω, Y ω ^ (2 * e) ∂μ) ^ (1 / ((e : ℝ) / ((e : ℝ) - 1))) := by
    rw [momR, ← Real.rpow_natCast (_ ^ _) (2 * e - 2), ← Real.rpow_mul hI]
    congr 1
    rw [hcast, Nat.cast_mul, Nat.cast_ofNat, one_div, inv_div, mul_inv, div_eq_mul_inv]
    ring
  rw [hm, inv_eq_one_div]
  exact h

/-- When the normalized coefficient-derivative sum cancels `G`, the norm
of the initial moment term plus the first expansion term is at most
`2e E[sgnS * ‖Y₀‖^(2e - 2)]` under the stated integrability assumptions. -/
theorem first_order_sum_le {St : Type*} [Fintype St] {a Y : St → Ω → ℝ → ℂ} {ξ : St → Ω → ℝ}
    {Y₀ G : Ω → ℂ} {q : ℝ} {e : ℕ} (he : 1 ≤ e) {kp : ℕ → St → ℝ} (hk1 : ∀ s, kp 1 s = q)
    (hcan : ∀ ω, ∑ s, (q : ℂ) * deriv (a s ω) (ξ s ω) = -G ω)
    (hY₀ : ∀ s ω, Y s ω (ξ s ω) = Y₀ ω)
    (ha : ∀ s ω, Differentiable ℝ (a s ω)) (hY : ∀ s ω, Differentiable ℝ (Y s ω))
    (hI3 : ∀ s, Integrable (fun ω => deriv (a s ω) (ξ s ω) * Wpow e (Y₀ ω)) μ)
    (hI4 : ∀ s, Integrable
      (fun ω => deriv (fun t => a s ω t * Wpow e (Y s ω t)) (ξ s ω)) μ)
    (hI5 : Integrable (fun ω => sgnS q (fun s => a s ω (ξ s ω)) (fun s => deriv (Y s ω) (ξ s ω)) *
      ‖Y₀ ω‖ ^ (2 * e - 2)) μ) :
    ‖(∫ ω, G ω * Wpow e (Y₀ ω) ∂μ) + ∑ s, ((kp 1 s / (1 : ℕ).factorial : ℝ) : ℂ) *
        ∫ ω, iteratedDeriv 1 (fun t => a s ω t * Wpow e (Y s ω t)) (ξ s ω) ∂μ‖ ≤
      2 * e * ∫ ω, sgnS q (fun s => a s ω (ξ s ω)) (fun s => deriv (Y s ω) (ξ s ω)) *
        ‖Y₀ ω‖ ^ (2 * e - 2) ∂μ := by
  classical
  let W' : St → Ω → ℂ := fun s ω => dWpow e (Y s ω (ξ s ω)) (deriv (Y s ω) (ξ s ω))
  have hWW := fun s ω => Wpow_deriv ((hY s ω).differentiableAt.hasDerivAt (x := ξ s ω)) he
  have hW' : ∀ s ω, HasDerivAt (fun r => Wpow e (Y s ω r)) (W' s ω) (ξ s ω) :=
    fun s ω => (hWW s ω).1
  have hd : ∀ s ω, deriv (fun t => a s ω t * Wpow e (Y s ω t)) (ξ s ω) =
      deriv (a s ω) (ξ s ω) * Wpow e (Y₀ ω) + a s ω (ξ s ω) * W' s ω := fun s ω => by
    rw [(((ha s ω).differentiableAt.hasDerivAt (x := ξ s ω)).fun_mul (hW' s ω)).deriv, hY₀]
  have hI6 : ∀ s, Integrable (fun ω => a s ω (ξ s ω) * W' s ω) μ := fun s => by
    refine ((hI4 s).sub (hI3 s)).congr (Eventually.of_forall fun ω => ?_)
    simp only [Pi.sub_apply, hd]; ring
  have h1 : ∑ s, ((kp 1 s / (1 : ℕ).factorial : ℝ) : ℂ) *
        ∫ ω, iteratedDeriv 1 (fun t => a s ω t * Wpow e (Y s ω t)) (ξ s ω) ∂μ =
      -(∫ ω, G ω * Wpow e (Y₀ ω) ∂μ) + ∑ s, (q : ℂ) * ∫ ω, a s ω (ξ s ω) * W' s ω ∂μ := by
    have e1 : ∀ s, ((kp 1 s / (1 : ℕ).factorial : ℝ) : ℂ) *
          ∫ ω, iteratedDeriv 1 (fun t => a s ω t * Wpow e (Y s ω t)) (ξ s ω) ∂μ =
        (∫ ω, (q : ℂ) * (deriv (a s ω) (ξ s ω) * Wpow e (Y₀ ω)) ∂μ) +
          (q : ℂ) * ∫ ω, a s ω (ξ s ω) * W' s ω ∂μ := fun s => by
      simp only [hk1, Nat.factorial_one, Nat.cast_one, div_one, iteratedDeriv_one, hd]
      rw [integral_add (hI3 s) (hI6 s), mul_add, integral_const_mul]
    rw [sum_congr rfl fun s _ => e1 s, sum_add_distrib, ← integral_finsetSum _ fun s _ =>
      (hI3 s).const_mul _, ← integral_neg]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only
    rw [← neg_mul, ← hcan ω, sum_mul]
    exact sum_congr rfl fun s _ => by ring
  have h3 : ‖∑ s, (q : ℂ) * ∫ ω, a s ω (ξ s ω) * W' s ω ∂μ‖ ≤
      2 * e * ∫ ω, sgnS q (fun s => a s ω (ξ s ω)) (fun s => deriv (Y s ω) (ξ s ω)) *
        ‖Y₀ ω‖ ^ (2 * e - 2) ∂μ := by
    have e2 : ∑ s, (q : ℂ) * ∫ ω, a s ω (ξ s ω) * W' s ω ∂μ =
        ∫ ω, (q : ℂ) * ∑ s, a s ω (ξ s ω) * W' s ω ∂μ := by
      simp only [← integral_const_mul]
      rw [← integral_finsetSum _ fun s _ => (hI6 s).const_mul _]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only [mul_sum]
    rw [e2, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hI5.const_mul _) (Eventually.of_forall fun ω => ?_)
    have h := sum_a_dWpow q he (Y₀ ω) (fun s => a s ω (ξ s ω)) (fun s => deriv (Y s ω) (ξ s ω))
    have e3 : (q : ℂ) * ∑ s, a s ω (ξ s ω) * W' s ω =
        (q : ℂ) * ∑ s, a s ω (ξ s ω) * dWpow e (Y₀ ω) (deriv (Y s ω) (ξ s ω)) := by
      simp only [W', hY₀]
    rw [e3]
    exact h.trans (le_of_eq (by ring))
  rw [h1, add_neg_cancel_left]
  exact h3

/-- `first_order_sum_le` for bounded measurable data. -/
theorem first_order_sum_le_bdd [IsFiniteMeasure μ] {St : Type*} [Fintype St]
    {a Y : St → Ω → ℝ → ℂ} {ξ : St → Ω → ℝ} {Y₀ G : Ω → ℂ} {q : ℝ} (hq : 0 ≤ q) {e : ℕ}
    (he : 1 ≤ e) {kp : ℕ → St → ℝ} (hk1 : ∀ s, kp 1 s = q)
    (hcan : ∀ ω, ∑ s, (q : ℂ) * deriv (a s ω) (ξ s ω) = -G ω)
    (hY₀ : ∀ s ω, Y s ω (ξ s ω) = Y₀ ω)
    (da : ∀ s ω, Differentiable ℝ (a s ω)) (dy : ∀ s ω, Differentiable ℝ (Y s ω))
    (ma0 : ∀ s, AEStronglyMeasurable (fun ω => a s ω (ξ s ω)) μ)
    (ma1 : ∀ s, AEStronglyMeasurable (fun ω => deriv (a s ω) (ξ s ω)) μ)
    (my1 : ∀ s, AEStronglyMeasurable (fun ω => deriv (Y s ω) (ξ s ω)) μ)
    (my : AEStronglyMeasurable Y₀ μ) {M : ℝ} (hM : 0 ≤ M)
    (a0 : ∀ s ω, ‖a s ω (ξ s ω)‖ ≤ M) (a1 : ∀ s ω, ‖deriv (a s ω) (ξ s ω)‖ ≤ M)
    (y1 : ∀ s ω, ‖deriv (Y s ω) (ξ s ω)‖ ≤ M) (hY0 : ∀ ω, ‖Y₀ ω‖ ≤ M) :
    ‖(∫ ω, G ω * Wpow e (Y₀ ω) ∂μ) + ∑ s, ((kp 1 s / (1 : ℕ).factorial : ℝ) : ℂ) *
        ∫ ω, iteratedDeriv 1 (fun t => a s ω t * Wpow e (Y s ω t)) (ξ s ω) ∂μ‖ ≤
      2 * e * ∫ ω, sgnS q (fun s => a s ω (ξ s ω)) (fun s => deriv (Y s ω) (ξ s ω)) *
        ‖Y₀ ω‖ ^ (2 * e - 2) ∂μ := by
  have mW : AEStronglyMeasurable (fun ω => Wpow e (Y₀ ω)) μ :=
    (Wpow_continuous e).comp_aestronglyMeasurable my
  have bW : ∀ ω, ‖Wpow e (Y₀ ω)‖ ≤ M ^ (2 * e - 1) := fun ω => by
    rw [Wpow_norm he]; exact pow_le_pow_left₀ (norm_nonneg _) (hY0 ω) _
  have I3 : ∀ s, Integrable (fun ω => deriv (a s ω) (ξ s ω) * Wpow e (Y₀ ω)) μ :=
    fun s => Integrable.of_bound ((ma1 s).mul mW) (M * M ^ (2 * e - 1))
      (Eventually.of_forall fun ω => by
        rw [norm_mul]; exact mul_le_mul (a1 s ω) (bW ω) (norm_nonneg _) hM)
  refine first_order_sum_le he hk1 hcan hY₀ da dy I3 (fun s => ?_) ?_
  · have e1 : (fun ω => deriv (fun t => a s ω t * Wpow e (Y s ω t)) (ξ s ω)) =
        fun ω => deriv (a s ω) (ξ s ω) * Wpow e (Y₀ ω) +
          a s ω (ξ s ω) * dWpow e (Y₀ ω) (deriv (Y s ω) (ξ s ω)) := by
      funext ω
      rw [(((da s ω).differentiableAt.hasDerivAt (x := ξ s ω)).fun_mul
        (Wpow_deriv ((dy s ω).differentiableAt.hasDerivAt (x := ξ s ω)) he).1).deriv, hY₀]
    rw [e1]
    have md : AEStronglyMeasurable (fun ω => dWpow e (Y₀ ω) (deriv (Y s ω) (ξ s ω))) μ :=
      dWpow_meas e my (my1 s)
    have hb : ∀ ω, ‖dWpow e (Y₀ ω) (deriv (Y s ω) (ξ s ω))‖ ≤ 2 * e * (M * M ^ (2 * e - 2)) := by
      intro ω
      have h2 := (Wpow_deriv ((dy s ω).differentiableAt.hasDerivAt (x := ξ s ω)) he).2
      rw [hY₀] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left (mul_le_mul (y1 s ω)
        (pow_le_pow_left₀ (norm_nonneg _) (hY0 ω) _) (by positivity) hM) (by positivity))
    have I7 : Integrable (fun ω => a s ω (ξ s ω) * dWpow e (Y₀ ω) (deriv (Y s ω) (ξ s ω))) μ := by
      refine Integrable.of_bound ((ma0 s).mul md) (M * (2 * e * (M * M ^ (2 * e - 2))))
        (Eventually.of_forall fun ω => ?_)
      rw [norm_mul]
      exact mul_le_mul (a0 s ω) (hb ω) (norm_nonneg _) hM
    exact (I3 s).add I7
  · refine Integrable.of_bound ((sgnS_meas ma0 my1).mul ((my).norm.pow _))
      (2 * (q * ∑ _s : St, M * M) * M ^ (2 * e - 2)) (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sgnS_nonneg _ _ _) (by positivity))]
    refine mul_le_mul ((sgnS_le_abs hq _ _).trans ?_) (pow_le_pow_left₀ (norm_nonneg _) (hY0 ω) _)
      (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_le_sum fun s _ =>
      mul_le_mul (a0 s ω) (y1 s ω) (norm_nonneg _) hM) hq) zero_le_two

end One

/-! ### Families -/

section Family
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {U : ℕ → Type*}

/-- **Hölder's inequality for a dominated family**: `W ≺ b`, `0 ≤ W, Y ≤ n^C` and `b ≥ n^{-C}` give
`E[W Y^{2e-2}] ≺ b (E Y^{2e})^{(2e-2)/(2e)}`. Compared with `expectation_mul_pow` there is no
additive term on the right. -/
theorem expectation_mul_pow_sharp {W Y : ∀ n, U n → Ω n → ℝ} {b : ∀ n, U n → ℝ} {C : ℝ}
    (hC : 0 ≤ C) {e : ℕ} (he : 1 ≤ e)
    (hW0 : ∀ n u ω, 0 ≤ W n u ω) (hY0 : ∀ n u ω, 0 ≤ Y n u ω)
    (hWm : ∀ n u, AEStronglyMeasurable (W n u) (μ n))
    (hYm : ∀ n u, AEStronglyMeasurable (Y n u) (μ n))
    (hWC : ∀ᶠ n : ℕ in atTop, ∀ u ω, W n u ω ≤ (n : ℝ) ^ C)
    (hYC : ∀ᶠ n : ℕ in atTop, ∀ u ω, Y n u ω ≤ (n : ℝ) ^ C)
    (hb : ∀ᶠ n : ℕ in atTop, ∀ u, (n : ℝ) ^ (-C) ≤ b n u)
    (h : SDom μ W (fun n u _ => b n u)) :
    DDom (fun n u => ∫ ω, W n u ω * Y n u ω ^ (2 * e - 2) ∂(μ n))
      (fun n u => b n u * momR (μ n) (Y n u) e ^ (2 * e - 2)) := by
  intro ε hε
  have he0 : (0 : ℝ) < e := by exact_mod_cast he
  have hD : 0 < (e : ℝ) * (2 * C + 1) := by positivity
  filter_upwards [h (ε / 2) (half_pos hε) ((e : ℝ) * (2 * C + 1)) hD, hWC, hYC, hb,
    eventually_one_le_natCast, eventually_le_rpow 2 (half_pos hε)] with n h1 h2 h3 h4 hn hx2 u
  have h0 : (0 : ℝ) < n := lt_of_lt_of_le one_pos hn
  set x := (n : ℝ) ^ (ε / 2) with hx
  have hx0 : 0 < x := Real.rpow_pos_of_pos h0 _
  set S : Set (Ω n) := {ω | x * b n u < W n u ω} with hS
  set T := (n : ℝ) ^ C with hT
  have hT0 : 0 ≤ T := Real.rpow_nonneg h0.le _
  have hb0 : 0 ≤ b n u := (Real.rpow_nonneg h0.le _).trans (h4 u)
  have hSm : NullMeasurableSet S (μ n) :=
    nullMeasurableSet_lt aemeasurable_const (hWm n u).aemeasurable
  have hi0 : ∀ ω, 0 ≤ S.indicator (fun _ => (1 : ℝ)) ω := fun ω =>
    Set.indicator_nonneg (fun _ _ => zero_le_one) ω
  have hi1 : ∀ ω, S.indicator (fun _ => (1 : ℝ)) ω ≤ 1 := fun ω => by
    by_cases hω : ω ∈ S <;> simp [hω]
  have hYp : ∀ ω, Y n u ω ^ (2 * e - 2) ≤ T ^ (2 * e - 2) := fun ω =>
    pow_le_pow_left₀ (hY0 n u ω) (h3 u ω) _
  have hYi : Integrable (fun ω => Y n u ω ^ (2 * e - 2)) (μ n) :=
    Integrable.of_bound ((hYm n u).pow _) (T ^ (2 * e - 2)) (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hY0 n u ω) _)]
      exact hYp ω)
  have hWYi : Integrable (fun ω => W n u ω * Y n u ω ^ (2 * e - 2)) (μ n) :=
    Integrable.of_bound ((hWm n u).mul ((hYm n u).pow _)) (T * T ^ (2 * e - 2))
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (hW0 n u ω) (pow_nonneg (hY0 n u ω) _))]
        exact mul_le_mul (h2 u ω) (hYp ω) (pow_nonneg (hY0 n u ω) _) hT0)
  have hIi : Integrable
      (fun ω => S.indicator (fun _ => (1 : ℝ)) ω * Y n u ω ^ (2 * e - 2)) (μ n) :=
    Integrable.of_bound
      (((integrable_const (1 : ℝ)).indicator₀ hSm).aestronglyMeasurable.mul ((hYm n u).pow _))
      (1 * T ^ (2 * e - 2)) (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hi0 ω) (pow_nonneg (hY0 n u ω) _))]
        exact mul_le_mul (hi1 ω) (hYp ω) (pow_nonneg (hY0 n u ω) _) zero_le_one)
  have hpt : ∀ ω, W n u ω * Y n u ω ^ (2 * e - 2) ≤ x * b n u * Y n u ω ^ (2 * e - 2) +
      T * (S.indicator (fun _ => (1 : ℝ)) ω * Y n u ω ^ (2 * e - 2)) := by
    intro ω
    have hY2 := pow_nonneg (hY0 n u ω) (2 * e - 2)
    by_cases hω : ω ∈ S
    · rw [Set.indicator_of_mem hω, one_mul]
      have h5 : 0 ≤ x * b n u * Y n u ω ^ (2 * e - 2) :=
        mul_nonneg (mul_nonneg hx0.le hb0) hY2
      have h6 := mul_le_mul_of_nonneg_right (h2 u ω) hY2
      linarith
    · rw [Set.indicator_of_notMem hω, zero_mul, mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_right (not_lt.mp hω) hY2
  have hE : ∫ ω, W n u ω * Y n u ω ^ (2 * e - 2) ∂(μ n) ≤
      x * b n u * ∫ ω, Y n u ω ^ (2 * e - 2) ∂(μ n) +
        T * ∫ ω, S.indicator (fun _ => (1 : ℝ)) ω * Y n u ω ^ (2 * e - 2) ∂(μ n) := by
    have hsum : Integrable (fun ω => x * b n u * Y n u ω ^ (2 * e - 2) +
        T * (S.indicator (fun _ => (1 : ℝ)) ω * Y n u ω ^ (2 * e - 2))) (μ n) :=
      (hYi.const_mul (x * b n u)).add (hIi.const_mul T)
    refine (integral_mono hWYi hsum hpt).trans (le_of_eq ?_)
    rw [integral_add (hYi.const_mul _) (hIi.const_mul _), integral_const_mul,
      integral_const_mul]
  have hM0 : 0 ≤ momR (μ n) (Y n u) e :=
    Real.rpow_nonneg (integral_nonneg fun ω => pow_nonneg (hY0 n u ω) _) _
  have hMp : 0 ≤ momR (μ n) (Y n u) e ^ (2 * e - 2) := pow_nonneg hM0 _
  have hlyap : ∫ ω, Y n u ω ^ (2 * e - 2) ∂(μ n) ≤ momR (μ n) (Y n u) e ^ (2 * e - 2) := by
    have hI : 0 ≤ ∫ ω, Y n u ω ^ (2 * e) ∂(μ n) :=
      integral_nonneg fun ω => pow_nonneg (hY0 n u ω) _
    have hL := Lyapunov.lyapunov (μ := μ n) (Y n u) T (hY0 n u)
      (h3 u) (hYm n u) (j := 2 * e - 2) (N := 2 * e) (by omega) (by omega)
    refine hL.trans (le_of_eq ?_)
    rw [momR, ← Real.rpow_natCast (_ ^ _) (2 * e - 2), ← Real.rpow_mul hI]
    congr 1
    rw [div_eq_inv_mul]
  have hq : (μ n).real S ^ ((e : ℝ)⁻¹) ≤ (n : ℝ) ^ (-(2 * C + 1)) := by
    refine (Real.rpow_le_rpow measureReal_nonneg (h1 u) (inv_nonneg.mpr he0.le)).trans
      (le_of_eq ?_)
    rw [← Real.rpow_mul h0.le]
    congr 1
    field_simp
  have hInd : ∫ ω, S.indicator (fun _ => (1 : ℝ)) ω * Y n u ω ^ (2 * e - 2) ∂(μ n) ≤
      (n : ℝ) ^ (-(2 * C + 1)) * momR (μ n) (Y n u) e ^ (2 * e - 2) :=
    (indicator_holder (hY0 n u) (h3 u) (hYm n u) hSm he).trans
      (mul_le_mul_of_nonneg_right hq hMp)
  have hTb : T * (n : ℝ) ^ (-(2 * C + 1)) ≤ b n u := by
    calc T * (n : ℝ) ^ (-(2 * C + 1)) = (n : ℝ) ^ (-C - 1) := by
          rw [hT, ← Real.rpow_add h0]; congr 1; ring
      _ ≤ (n : ℝ) ^ (-C) := Real.rpow_le_rpow_of_exponent_le hn (by linarith)
      _ ≤ b n u := h4 u
  have hbM : 0 ≤ b n u * momR (μ n) (Y n u) e ^ (2 * e - 2) := mul_nonneg hb0 hMp
  have hxx : (n : ℝ) ^ ε = x * x := by
    rw [hx, ← Real.rpow_add h0]; congr 1; ring
  calc ∫ ω, W n u ω * Y n u ω ^ (2 * e - 2) ∂(μ n)
      ≤ x * b n u * momR (μ n) (Y n u) e ^ (2 * e - 2) +
        T * ((n : ℝ) ^ (-(2 * C + 1)) * momR (μ n) (Y n u) e ^ (2 * e - 2)) :=
        hE.trans (add_le_add (mul_le_mul_of_nonneg_left hlyap (mul_nonneg hx0.le hb0))
          (mul_le_mul_of_nonneg_left hInd hT0))
    _ = x * (b n u * momR (μ n) (Y n u) e ^ (2 * e - 2)) +
        T * (n : ℝ) ^ (-(2 * C + 1)) * momR (μ n) (Y n u) e ^ (2 * e - 2) := by ring
    _ ≤ x * (b n u * momR (μ n) (Y n u) e ^ (2 * e - 2)) +
        b n u * momR (μ n) (Y n u) e ^ (2 * e - 2) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hTb hMp)
    _ ≤ x * x * (b n u * momR (μ n) (Y n u) e ^ (2 * e - 2)) := by
        have h5 := mul_le_mul_of_nonneg_right hx2 hbM
        have h6 := mul_le_mul_of_nonneg_left h5 hx0.le
        linarith
    _ = (n : ℝ) ^ ε * (b n u * momR (μ n) (Y n u) e ^ (2 * e - 2)) := by rw [hxx]

end Family

/-! ### The three terms for the data of the recursion -/

section Step
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {V St : ℕ → Type*} [∀ n, Fintype (St n)]
  {a Y : ∀ n, V n → St n → Ω n → ℝ → ℂ} {ξ : ∀ n, St n → Ω n → ℝ}
  {Y₀ G : ∀ n, V n → Ω n → ℂ} {kp : ℕ → ∀ n, St n → ℝ} {c : ℕ → ℕ → ℝ} {ψ : ∀ n, V n → ℝ}

/-- The first term plus `𝒳_1`, for large `n`. -/
theorem StepData2.first_le (H : StepData2 μ a Y ξ Y₀ G kp c ψ) {e : ℕ} (he : 1 ≤ e) :
    ∀ᶠ n : ℕ in atTop, ∀ v,
      ‖(∫ ω, G n v ω * Wpow e (Y₀ n v ω) ∂(μ n)) +
        ∑ s, ((kp 1 n s / (1 : ℕ).factorial : ℝ) : ℂ) *
          ∫ ω, iteratedDeriv 1 (fun t => a n v s ω t * Wpow e (Y n v s ω t)) (ξ n s ω) ∂(μ n)‖ ≤
      2 * e * ∫ ω, sgnS (n : ℝ)⁻¹ (fun s => a n v s ω (ξ n s ω))
        (fun s => deriv (Y n v s ω) (ξ n s ω)) * ‖Y₀ n v ω‖ ^ (2 * e - 2) ∂(μ n) := by
  obtain ⟨C, -, -, hA, hY, hY0, -⟩ := H.bdd 1
  filter_upwards [hA, hY, hY0] with n hA hY hY0 v
  set M := (n : ℝ) ^ C
  have hM : 0 ≤ M := Real.rpow_nonneg (Nat.cast_nonneg n) _
  refine first_order_sum_le_bdd (μ := μ n) (a := a n v) (Y := Y n v) (ξ := ξ n) (Y₀ := Y₀ n v)
    (G := G n v) (q := (n : ℝ)⁻¹) (kp := fun k s => kp k n s) (inv_nonneg.mpr (Nat.cast_nonneg n))
    he (H.kp_one n) (H.cancel n v) (H.at_entry n v)
    (fun s ω => (H.smooth_a 1 n v s ω).differentiable (by simp))
    (fun s ω => (H.smooth_Y 1 n v s ω).differentiable (by simp)) (fun s => ?_)
    (fun s => ?_) (fun s => ?_) (H.meas_Y₀ n v) hM (fun s ω => ?_) (fun s ω => ?_)
    (fun s ω => ?_) (hY0 v)
  · simpa only [iteratedDeriv_zero] using H.meas_a 0 n v s
  · simpa only [iteratedDeriv_one] using H.meas_a 1 n v s
  · simpa only [iteratedDeriv_one] using H.meas_Y 1 n v s
  · simpa only [iteratedDeriv_zero] using hA v s ω 0 (by omega)
  · simpa only [iteratedDeriv_one] using hA v s ω 1 le_rfl
  · simpa only [iteratedDeriv_one] using hY v s ω 1 le_rfl

/-- For the signed recursion data and `e ≥ 1`, the norm of the initial
term plus the first expansion term is deterministically dominated by
`ψ²` times the normalized even moment to the power `2e - 2`. -/
theorem StepData2.terms_i (H : StepData2 μ a Y ξ Y₀ G kp c ψ) {e : ℕ} (he : 1 ≤ e) :
    DDom (fun n v => ‖(∫ ω, G n v ω * Wpow e (Y₀ n v ω) ∂(μ n)) +
        ∑ s, ((kp 1 n s / (1 : ℕ).factorial : ℝ) : ℂ) *
          ∫ ω, iteratedDeriv 1 (fun t => a n v s ω t * Wpow e (Y n v s ω t)) (ξ n s ω) ∂(μ n)‖)
      (fun n v => ψ n v ^ 2 * momNorm (μ n) (Y₀ n v) e ^ (2 * e - 2)) := by
  obtain ⟨C0, hC0, card0, hA0, hY0, hYb, hψ0⟩ := H.bdd 1
  have hP : ∀ n v, 0 ≤ momNorm (μ n) (Y₀ n v) e := fun n v =>
    Real.rpow_nonneg (integral_nonneg fun ω => by positivity) _
  have hb0 : ∀ n v, 0 ≤ ψ n v ^ 2 * momNorm (μ n) (Y₀ n v) e ^ (2 * e - 2) := fun n v =>
    mul_nonneg (sq_nonneg _) (pow_nonneg (hP n v) _)
  let W1 : ∀ n, V n → Ω n → ℝ := fun n v ω => sgnS (n : ℝ)⁻¹ (fun s => a n v s ω (ξ n s ω))
    (fun s => deriv (Y n v s ω) (ξ n s ω))
  have hW10 : ∀ n v ω, 0 ≤ W1 n v ω := fun n v ω => sgnS_nonneg _ _ _
  have t1 : DDom (fun n v => ∫ ω, W1 n v ω * ‖Y₀ n v ω‖ ^ (2 * e - 2) ∂(μ n))
      (fun n v => ψ n v ^ 2 * momNorm (μ n) (Y₀ n v) e ^ (2 * e - 2)) := by
    refine (expectation_mul_pow_sharp (W := W1) (Y := fun n v ω => ‖Y₀ n v ω‖)
      (b := fun n v => ψ n v ^ 2) (C := C0 * (2 * e : ℕ) + 3 * C0 + 1) (by positivity) he hW10
      (fun _ _ _ => norm_nonneg _) (fun n v => ?_) (fun n v => (H.meas_Y₀ n v).norm) ?_ ?_ ?_
      H.second).mono_right fun n v => le_rfl
    · have h0 : ∀ s, AEStronglyMeasurable (fun ω => a n v s ω (ξ n s ω)) (μ n) := fun s => by
        simpa only [iteratedDeriv_zero] using H.meas_a 0 n v s
      have h1 : ∀ s, AEStronglyMeasurable (fun ω => deriv (Y n v s ω) (ξ n s ω)) (μ n) :=
        fun s => by simpa only [iteratedDeriv_one] using H.meas_Y 1 n v s
      exact sgnS_meas h0 h1
    · filter_upwards [card0, hA0, hY0, eventually_one_le_natCast, eventually_ge_atTop 2]
        with n h1 h2 h3 hn hn2 v ω
      have hn0 : (0 : ℝ) < n := lt_of_lt_of_le one_pos hn
      have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      set M := (n : ℝ) ^ C0
      have hM : 0 ≤ M := (Real.rpow_pos_of_pos hn0 _).le
      have hq : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr hn0.le
      calc W1 n v ω
          ≤ 2 * ((n : ℝ)⁻¹ * ∑ s, ‖a n v s ω (ξ n s ω)‖ * ‖deriv (Y n v s ω) (ξ n s ω)‖) :=
            sgnS_le_abs hq _ _
        _ ≤ 2 * (1 * ∑ _s : St n, M * M) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul (inv_le_one_of_one_le₀ hn)
              (sum_le_sum fun s _ => mul_le_mul ?_ ?_ (norm_nonneg _) hM)
              (sum_nonneg fun s _ => by positivity) zero_le_one) zero_le_two
            · simpa only [iteratedDeriv_zero] using h2 v s ω 0 (by omega)
            · simpa only [iteratedDeriv_one] using h3 v s ω 1 le_rfl
        _ = 2 * (Fintype.card (St n) * (M * M)) := by simp
        _ ≤ 2 * (M * (M * M)) := by
            gcongr
        _ = 2 * (n : ℝ) ^ (3 * C0) := by
            rw [show 3 * C0 = C0 + (C0 + C0) by ring, Real.rpow_add hn0, Real.rpow_add hn0]
        _ ≤ (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (3 * C0) := by
            rw [Real.rpow_one]
            exact mul_le_mul_of_nonneg_right hn2' (Real.rpow_nonneg hn0.le _)
        _ ≤ _ := by
            rw [← Real.rpow_add hn0]
            exact Real.rpow_le_rpow_of_exponent_le hn (by
              have : 0 ≤ C0 * ((2 * e : ℕ) : ℝ) := by positivity
              linarith)
    · filter_upwards [hYb, eventually_one_le_natCast] with n h hn v ω
      refine (h v ω).trans (Real.rpow_le_rpow_of_exponent_le hn ?_)
      have : 0 ≤ C0 * ((2 * e : ℕ) : ℝ) := by positivity
      linarith
    · filter_upwards [hψ0, eventually_one_le_natCast] with n h hn v
      have hn0 : (0 : ℝ) < n := lt_of_lt_of_le one_pos hn
      calc (n : ℝ) ^ (-(C0 * (2 * e : ℕ) + 3 * C0 + 1)) ≤ (n : ℝ) ^ (-C0 * ((2 : ℕ) : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hn (by
              have : 0 ≤ C0 * ((2 * e : ℕ) : ℝ) := by positivity
              push_cast at this ⊢
              linarith)
        _ = ((n : ℝ) ^ (-C0)) ^ 2 := by rw [Real.rpow_mul hn0.le, Real.rpow_natCast]
        _ ≤ ψ n v ^ 2 := pow_le_pow_left₀ (Real.rpow_pos_of_pos hn0 _).le (h v) _
  refine (DDom.const_mul (c := 2 * (e : ℝ)) (by positivity) hb0 t1).mono_left ?_
  filter_upwards [H.first_le he] with n h v
  exact h v

/-- For the signed recursion data, `e ≥ 1`, and `k ≥ 2`, the expansion term
of order `k` is deterministically dominated by the displayed sum of powers
of `ψ` and normalized even moments. -/
theorem StepData2.terms_ii (H : StepData2 μ a Y ξ Y₀ G kp c ψ) {e : ℕ} (he : 1 ≤ e) {k : ℕ}
    (hk : 2 ≤ k) :
    DDom (fun n v => ‖∑ s, ((kp k n s / k.factorial : ℝ) : ℂ) *
        ∫ ω, iteratedDeriv k (fun t => a n v s ω t * Wpow e (Y n v s ω t)) (ξ n s ω) ∂(μ n)‖)
      (fun n v => ∑ j ∈ Icc 1 (2 * e),
        ψ n v ^ j * momNorm (μ n) (Y₀ n v) e ^ (2 * e - j)) := by
  obtain ⟨C, hC, h1, h2, h3, h4, h5⟩ := H.bdd k
  obtain ⟨Ck, hCk, hkp⟩ := H.kp_le k hk
  have h := higher_cumulants_i (a := a) (Y := Y) (t₀ := ξ) (Y₀ := Y₀) (H.siteData k hC h1 h4) he
    H.at_entry (H.smooth_a k) (H.smooth_Y k) h2 h3 (kap := kp k) hCk (fun n _ s => hkp n s)
    H.ψ_nonneg h5 (H.higher e k he hk)
  refine (h.mono_right fun n v => le_rfl).mono_left (Eventually.of_forall fun n v => le_of_eq ?_)
  simp only [Wpow, mul_assoc]

omit [∀ n, IsProbabilityMeasure (μ n)] in
/-- For every positive decay exponent, some expansion order makes both
the sum of remainder norms and each individual norm eventually at most
the prescribed negative size power, uniformly in the labels. -/
theorem StepData2.terms_iii (H : StepData2 μ a Y ξ Y₀ G kp c ψ) {e : ℕ} (he : 1 ≤ e) {D : ℝ}
    (hD : 0 < D) : ∃ l : ℕ, 1 ≤ l ∧ ∀ᶠ n : ℕ in atTop, ∀ v,
      (∑ s, ‖(∫ ω, (ξ n s ω : ℂ) * (a n v s ω (ξ n s ω) * Wpow e (Y n v s ω (ξ n s ω))) ∂(μ n)) -
        ∑ k ∈ Icc 1 l, ((kp k n s / k.factorial : ℝ) : ℂ) *
          ∫ ω, iteratedDeriv k (fun t => a n v s ω t * Wpow e (Y n v s ω t)) (ξ n s ω) ∂(μ n)‖ ≤
        (n : ℝ) ^ (-D)) ∧
      ∀ s, ‖(∫ ω, (ξ n s ω : ℂ) * (a n v s ω (ξ n s ω) * Wpow e (Y n v s ω (ξ n s ω))) ∂(μ n)) -
        ∑ k ∈ Icc 1 l, ((kp k n s / k.factorial : ℝ) : ℂ) *
          ∫ ω, iteratedDeriv k (fun t => a n v s ω t * Wpow e (Y n v s ω t)) (ξ n s ω) ∂(μ n)‖ ≤
        (n : ℝ) ^ (-D) := by
  obtain ⟨l, hl, hr⟩ := H.remainder e he D hD
  refine ⟨l, hl, ?_⟩
  filter_upwards [hr] with n h v
  refine ⟨h v, fun s => le_trans ?_ (h v)⟩
  exact single_le_sum (f := fun s => ‖(∫ ω, (ξ n s ω : ℂ) *
      (a n v s ω (ξ n s ω) * Wpow e (Y n v s ω (ξ n s ω))) ∂(μ n)) -
    ∑ k ∈ Icc 1 l, ((kp k n s / k.factorial : ℝ) : ℂ) *
      ∫ ω, iteratedDeriv k (fun t => a n v s ω t * Wpow e (Y n v s ω t)) (ξ n s ω) ∂(μ n)‖)
    (fun s _ => norm_nonneg _) (mem_univ s)

end Step

end AnisotropicLocalLaws
