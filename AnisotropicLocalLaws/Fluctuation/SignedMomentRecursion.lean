import AnisotropicLocalLaws.Fluctuation.MomentRecursion

/-! # Moment bounds retaining first-order cancellation

`sgnS` sums the norms of the ordinary and conjugated first-order site sums.
`moment_split2` bounds an even moment using this quantity rather than separate site norms.
`StepData2` collects uniform hypotheses for this signed moment estimate.
`StepData2.dom` deduces stochastic domination by the comparison scale.
-/

open MeasureTheory Filter Finset
open scoped BigOperators

namespace AnisotropicLocalLaws

section One
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {St : Type*} [Fintype St]

/-- `|q ∑_s a_s y_s| + |q ∑_s a_s ȳ_s|`. -/
noncomputable def sgnS (q : ℝ) (a' y' : St → ℂ) : ℝ :=
  ‖(q : ℂ) * ∑ s, a' s * y' s‖ + ‖(q : ℂ) * ∑ s, a' s * starRingEnd ℂ (y' s)‖

theorem sgnS_nonneg (q : ℝ) (a' y' : St → ℂ) : 0 ≤ sgnS q a' y' := by
  unfold sgnS; positivity

theorem sgnS_le_abs {q : ℝ} (hq : 0 ≤ q) (a' y' : St → ℂ) :
    sgnS q a' y' ≤ 2 * (q * ∑ s, ‖a' s‖ * ‖y' s‖) := by
  unfold sgnS
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hq]
  have h1 : ‖∑ s, a' s * y' s‖ ≤ ∑ s, ‖a' s‖ * ‖y' s‖ :=
    (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun s _ => norm_mul _ _))
  have h2 : ‖∑ s, a' s * starRingEnd ℂ (y' s)‖ ≤ ∑ s, ‖a' s‖ * ‖y' s‖ :=
    (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun s _ => by
      rw [norm_mul, RCLike.norm_conj]))
  nlinarith [mul_le_mul_of_nonneg_left h1 hq, mul_le_mul_of_nonneg_left h2 hq]

/-- The first-order term of the moment identity, with its sign. -/
theorem sum_a_dWpow (q : ℝ) {e : ℕ} (he : 1 ≤ e) (w : ℂ) (a' y' : St → ℂ) :
    ‖(q : ℂ) * ∑ s, a' s * dWpow e w (y' s)‖ ≤ 2 * e * (sgnS q a' y' * ‖w‖ ^ (2 * e - 2)) := by
  set c1 : ℂ := ((e - 1 : ℕ) : ℂ) * w ^ (e - 1 - 1) * (starRingEnd ℂ w) ^ e
  set c2 : ℂ := w ^ (e - 1) * ((e : ℂ) * (starRingEnd ℂ w) ^ (e - 1))
  have hs : (q : ℂ) * ∑ s, a' s * dWpow e w (y' s) =
      c1 * ((q : ℂ) * ∑ s, a' s * y' s) +
        c2 * ((q : ℂ) * ∑ s, a' s * starRingEnd ℂ (y' s)) := by
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    simp only [dWpow, c1, c2]
    ring
  have hc1 : ‖c1‖ ≤ e * ‖w‖ ^ (2 * e - 2) := by
    simp only [c1, norm_mul, norm_pow, Complex.norm_natCast, RCLike.norm_conj]
    rcases eq_or_lt_of_le he with h | h
    · subst h; simp
    · have hx : ‖w‖ ^ (e - 1 - 1) * ‖w‖ ^ e = ‖w‖ ^ (2 * e - 2) := by
        rw [← pow_add]; congr 1; omega
      have hle : ((e - 1 : ℕ) : ℝ) ≤ e := by exact_mod_cast Nat.sub_le e 1
      calc ((e - 1 : ℕ) : ℝ) * ‖w‖ ^ (e - 1 - 1) * ‖w‖ ^ e
          = ((e - 1 : ℕ) : ℝ) * ‖w‖ ^ (2 * e - 2) := by rw [mul_assoc, hx]
        _ ≤ _ := mul_le_mul_of_nonneg_right hle (by positivity)
  have hc2 : ‖c2‖ = e * ‖w‖ ^ (2 * e - 2) := by
    simp only [c2, norm_mul, norm_pow, Complex.norm_natCast, RCLike.norm_conj]
    have hx : ‖w‖ ^ (2 * e - 2) = ‖w‖ ^ (e - 1) * ‖w‖ ^ (e - 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hx]; ring
  rw [hs]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul c1, norm_mul c2, hc2]
  have hW : 0 ≤ (e : ℝ) * ‖w‖ ^ (2 * e - 2) := by positivity
  have hA := norm_nonneg ((q : ℂ) * ∑ s, a' s * y' s)
  have hB := norm_nonneg ((q : ℂ) * ∑ s, a' s * starRingEnd ℂ (y' s))
  calc ‖c1‖ * ‖(q : ℂ) * ∑ s, a' s * y' s‖ +
        (e : ℝ) * ‖w‖ ^ (2 * e - 2) * ‖(q : ℂ) * ∑ s, a' s * starRingEnd ℂ (y' s)‖
      ≤ (e : ℝ) * ‖w‖ ^ (2 * e - 2) * ‖(q : ℂ) * ∑ s, a' s * y' s‖ +
        (e : ℝ) * ‖w‖ ^ (2 * e - 2) * ‖(q : ℂ) * ∑ s, a' s * starRingEnd ℂ (y' s)‖ :=
        add_le_add (mul_le_mul_of_nonneg_right hc1 hA) le_rfl
    _ = (e : ℝ) * (sgnS q a' y' * ‖w‖ ^ (2 * e - 2)) := by unfold sgnS; ring
    _ ≤ _ := by
        have : 0 ≤ sgnS q a' y' * ‖w‖ ^ (2 * e - 2) := mul_nonneg (sgnS_nonneg _ _ _) (by positivity)
        nlinarith

/-- **The moment identity, as a bound, with the sign of the first-order term kept.** -/
theorem moment_split2 {a Y : St → Ω → ℝ → ℂ} {ξ : St → Ω → ℝ} {Y₀ G : Ω → ℂ} {q : ℝ}
    {e : ℕ} (he : 1 ≤ e) {l : ℕ} (hl : 1 ≤ l) {kp : ℕ → St → ℝ} (hk1 : ∀ s, kp 1 s = q)
    (hid : ∀ ω, Y₀ ω = ∑ s, (ξ s ω : ℂ) * a s ω (ξ s ω) + G ω)
    (hcan : ∀ ω, ∑ s, (q : ℂ) * deriv (a s ω) (ξ s ω) = -G ω)
    (hY₀ : ∀ s ω, Y s ω (ξ s ω) = Y₀ ω)
    (ha : ∀ s ω, Differentiable ℝ (a s ω)) (hY : ∀ s ω, Differentiable ℝ (Y s ω))
    (hI1 : ∀ s, Integrable (fun ω => (ξ s ω : ℂ) * (a s ω (ξ s ω) * Wpow e (Y₀ ω))) μ)
    (hI2 : Integrable (fun ω => G ω * Wpow e (Y₀ ω)) μ)
    (hI3 : ∀ s, Integrable (fun ω => deriv (a s ω) (ξ s ω) * Wpow e (Y₀ ω)) μ)
    (hI4 : ∀ s, Integrable
      (fun ω => deriv (fun t => a s ω t * Wpow e (Y s ω t)) (ξ s ω)) μ)
    (hI5 : Integrable (fun ω => sgnS q (fun s => a s ω (ξ s ω)) (fun s => deriv (Y s ω) (ξ s ω)) *
      ‖Y₀ ω‖ ^ (2 * e - 2)) μ) :
    ∫ ω, ‖Y₀ ω‖ ^ (2 * e) ∂μ ≤
      2 * e * ∫ ω, sgnS q (fun s => a s ω (ξ s ω)) (fun s => deriv (Y s ω) (ξ s ω)) *
        ‖Y₀ ω‖ ^ (2 * e - 2) ∂μ +
      (∑ k ∈ Icc 2 l, ‖∑ s, ((kp k s / k.factorial : ℝ) : ℂ) *
        ∫ ω, iteratedDeriv k (fun t => a s ω t * Wpow e (Y s ω t)) (ξ s ω) ∂μ‖) +
      ∑ s, ‖(∫ ω, (ξ s ω : ℂ) * (a s ω (ξ s ω) * Wpow e (Y s ω (ξ s ω))) ∂μ) -
        ∑ k ∈ Icc 1 l, ((kp k s / k.factorial : ℝ) : ℂ) *
          ∫ ω, iteratedDeriv k (fun t => a s ω t * Wpow e (Y s ω t)) (ξ s ω) ∂μ‖ := by
  classical
  let W' : St → Ω → ℂ := fun s ω => dWpow e (Y s ω (ξ s ω)) (deriv (Y s ω) (ξ s ω))
  have hWW := fun s ω => Wpow_deriv ((hY s ω).differentiableAt.hasDerivAt (x := ξ s ω)) he
  have hW' : ∀ s ω, HasDerivAt (fun r => Wpow e (Y s ω r)) (W' s ω) (ξ s ω) := fun s ω => (hWW s ω).1
  have hd : ∀ s ω, deriv (fun t => a s ω t * Wpow e (Y s ω t)) (ξ s ω) =
      deriv (a s ω) (ξ s ω) * Wpow e (Y₀ ω) + a s ω (ξ s ω) * W' s ω := fun s ω => by
    rw [(((ha s ω).differentiableAt.hasDerivAt (x := ξ s ω)).fun_mul (hW' s ω)).deriv, hY₀]
  have hI6 : ∀ s, Integrable (fun ω => a s ω (ξ s ω) * W' s ω) μ := fun s => by
    refine ((hI4 s).sub (hI3 s)).congr (Eventually.of_forall fun ω => ?_)
    simp only [Pi.sub_apply, hd]; ring
  set T : ℕ → St → ℂ := fun k s => ((kp k s / k.factorial : ℝ) : ℂ) *
    ∫ ω, iteratedDeriv k (fun t => a s ω t * Wpow e (Y s ω t)) (ξ s ω) ∂μ with hT
  set X : St → ℂ := fun s => ∫ ω, (ξ s ω : ℂ) * (a s ω (ξ s ω) * Wpow e (Y s ω (ξ s ω))) ∂μ with hX
  have h0 : ((∫ ω, ‖Y₀ ω‖ ^ (2 * e) ∂μ : ℝ) : ℂ) =
      ∑ s, X s + ∫ ω, G ω * Wpow e (Y₀ ω) ∂μ := by
    rw [← integral_complex_ofReal, hX, ← integral_finsetSum _ (fun s _ => by
      simpa only [hY₀] using hI1 s), ← integral_add (integrable_finsetSum _ fun s _ => by
      simpa only [hY₀] using hI1 s) hI2]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [hY₀]
    rw [← mul_Wpow he]
    nth_rewrite 1 [hid ω]
    rw [add_mul, sum_mul]
    congr 1
    exact sum_congr rfl fun s _ => by ring
  have h1 : ∑ s, T 1 s = -(∫ ω, G ω * Wpow e (Y₀ ω) ∂μ) +
      ∑ s, (q : ℂ) * ∫ ω, a s ω (ξ s ω) * W' s ω ∂μ := by
    have e1 : ∀ s, T 1 s = (∫ ω, (q : ℂ) * (deriv (a s ω) (ξ s ω) * Wpow e (Y₀ ω)) ∂μ) +
        (q : ℂ) * ∫ ω, a s ω (ξ s ω) * W' s ω ∂μ := fun s => by
      simp only [hT, hk1, Nat.factorial_one, Nat.cast_one, div_one, iteratedDeriv_one, hd]
      rw [integral_add (hI3 s) (hI6 s), mul_add, integral_const_mul]
    rw [sum_congr rfl fun s _ => e1 s, sum_add_distrib, ← integral_finsetSum _ fun s _ =>
      (hI3 s).const_mul _, ← integral_neg]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only
    rw [← neg_mul, ← hcan ω, sum_mul]
    exact sum_congr rfl fun s _ => by ring
  have hsplit : ∀ s, ∑ k ∈ Icc 1 l, T k s = T 1 s + ∑ k ∈ Icc 2 l, T k s := fun s =>
    (add_sum_Ioc_eq_sum_Icc (f := fun k => T k s) hl).symm
  have h2 : ((∫ ω, ‖Y₀ ω‖ ^ (2 * e) ∂μ : ℝ) : ℂ) =
      ∑ s, (q : ℂ) * ∫ ω, a s ω (ξ s ω) * W' s ω ∂μ + ∑ k ∈ Icc 2 l, ∑ s, T k s +
        ∑ s, (X s - ∑ k ∈ Icc 1 l, T k s) := by
    rw [sum_sub_distrib, sum_congr rfl fun s _ => hsplit s, sum_add_distrib, h1, h0,
      sum_comm (s := Icc 2 l)]
    ring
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
  have hn0 : 0 ≤ ∫ ω, ‖Y₀ ω‖ ^ (2 * e) ∂μ := integral_nonneg fun ω => by positivity
  calc ∫ ω, ‖Y₀ ω‖ ^ (2 * e) ∂μ = ‖((∫ ω, ‖Y₀ ω‖ ^ (2 * e) ∂μ : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg hn0]
    _ ≤ _ := by
        rw [h2]
        exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h3
          (norm_sum_le _ _))) (norm_sum_le _ _))

theorem sgnS_meas {q : ℝ} {f g : St → Ω → ℂ} (hf : ∀ s, AEStronglyMeasurable (f s) μ)
    (hg : ∀ s, AEStronglyMeasurable (g s) μ) :
    AEStronglyMeasurable (fun ω => sgnS q (fun s => f s ω) (fun s => g s ω)) μ := by
  unfold sgnS
  refine (aestronglyMeasurable_const.mul (Finset.aestronglyMeasurable_fun_sum _ fun s _ =>
    (hf s).mul (hg s))).norm.add (aestronglyMeasurable_const.mul
      (Finset.aestronglyMeasurable_fun_sum _ fun s _ =>
        (hf s).mul ((Complex.continuous_conj).comp_aestronglyMeasurable (hg s)))).norm

/-- `moment_split2` for bounded measurable data. -/
theorem moment_split2_bdd [IsFiniteMeasure μ] {a Y : St → Ω → ℝ → ℂ} {ξ : St → Ω → ℝ}
    {Y₀ G : Ω → ℂ} {q : ℝ} (hq : 0 ≤ q) {e : ℕ} (he : 1 ≤ e) {l : ℕ} (hl : 1 ≤ l)
    {kp : ℕ → St → ℝ}
    (hk1 : ∀ s, kp 1 s = q) (hid : ∀ ω, Y₀ ω = ∑ s, (ξ s ω : ℂ) * a s ω (ξ s ω) + G ω)
    (hcan : ∀ ω, ∑ s, (q : ℂ) * deriv (a s ω) (ξ s ω) = -G ω)
    (hY₀ : ∀ s ω, Y s ω (ξ s ω) = Y₀ ω)
    (da : ∀ s ω, Differentiable ℝ (a s ω)) (dy : ∀ s ω, Differentiable ℝ (Y s ω))
    (mξ' : ∀ s, AEStronglyMeasurable (ξ s) μ)
    (ma0 : ∀ s, AEStronglyMeasurable (fun ω => a s ω (ξ s ω)) μ)
    (ma1 : ∀ s, AEStronglyMeasurable (fun ω => deriv (a s ω) (ξ s ω)) μ)
    (my1 : ∀ s, AEStronglyMeasurable (fun ω => deriv (Y s ω) (ξ s ω)) μ)
    (my : AEStronglyMeasurable Y₀ μ) {M : ℝ} (hM : 0 ≤ M) (hξ : ∀ s ω, |ξ s ω| ≤ 1)
    (a0 : ∀ s ω, ‖a s ω (ξ s ω)‖ ≤ M) (a1 : ∀ s ω, ‖deriv (a s ω) (ξ s ω)‖ ≤ M)
    (y1 : ∀ s ω, ‖deriv (Y s ω) (ξ s ω)‖ ≤ M) (hY0 : ∀ ω, ‖Y₀ ω‖ ≤ M) :
    ∫ ω, ‖Y₀ ω‖ ^ (2 * e) ∂μ ≤
      2 * e * ∫ ω, sgnS q (fun s => a s ω (ξ s ω)) (fun s => deriv (Y s ω) (ξ s ω)) *
        ‖Y₀ ω‖ ^ (2 * e - 2) ∂μ +
      (∑ k ∈ Icc 2 l, ‖∑ s, ((kp k s / k.factorial : ℝ) : ℂ) *
        ∫ ω, iteratedDeriv k (fun t => a s ω t * Wpow e (Y s ω t)) (ξ s ω) ∂μ‖) +
      ∑ s, ‖(∫ ω, (ξ s ω : ℂ) * (a s ω (ξ s ω) * Wpow e (Y s ω (ξ s ω))) ∂μ) -
        ∑ k ∈ Icc 1 l, ((kp k s / k.factorial : ℝ) : ℂ) *
          ∫ ω, iteratedDeriv k (fun t => a s ω t * Wpow e (Y s ω t)) (ξ s ω) ∂μ‖ := by
  have mW : AEStronglyMeasurable (fun ω => Wpow e (Y₀ ω)) μ :=
    (Wpow_continuous e).comp_aestronglyMeasurable my
  have bW : ∀ ω, ‖Wpow e (Y₀ ω)‖ ≤ M ^ (2 * e - 1) := fun ω => by
    rw [Wpow_norm he]; exact pow_le_pow_left₀ (norm_nonneg _) (hY0 ω) _
  have mξ : ∀ s, AEStronglyMeasurable (fun ω => (ξ s ω : ℂ)) μ := fun s =>
    Complex.continuous_ofReal.comp_aestronglyMeasurable (mξ' s)
  have I3 : ∀ s, Integrable (fun ω => deriv (a s ω) (ξ s ω) * Wpow e (Y₀ ω)) μ :=
    fun s => Integrable.of_bound ((ma1 s).mul mW) (M * M ^ (2 * e - 1))
      (Eventually.of_forall fun ω => by
        rw [norm_mul]; exact mul_le_mul (a1 s ω) (bW ω) (norm_nonneg _) hM)
  refine moment_split2 he hl hk1 hid hcan hY₀ da dy (fun s => ?_) ?_ I3 (fun s => ?_) ?_
  · refine Integrable.of_bound ((mξ s).mul ((ma0 s).mul mW)) (1 * (M * M ^ (2 * e - 1)))
      (Eventually.of_forall fun ω => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hξ s ω) (mul_le_mul (a0 s ω) (bW ω) (norm_nonneg _) hM)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
  · refine ((integrable_finsetSum univ fun s _ => (I3 s).const_mul
      (q : ℂ)).neg).congr (Eventually.of_forall fun ω => ?_)
    simp only [Pi.neg_apply]
    rw [← neg_neg (G ω), ← hcan ω, neg_mul, sum_mul]
    exact congrArg _ (sum_congr rfl fun s _ => by ring)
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

/-! ### The recursion for a family -/

section Step
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {V St : ℕ → Type*} [∀ n, Fintype (St n)]

/-- The data of the recursion, with the signed first-order term. -/
structure StepData2 (μ : ∀ n, Measure (Ω n)) (a Y : ∀ n, V n → St n → Ω n → ℝ → ℂ)
    (ξ : ∀ n, St n → Ω n → ℝ) (Y₀ G : ∀ n, V n → Ω n → ℂ) (kp : ℕ → ∀ n, St n → ℝ)
    (c : ℕ → ℕ → ℝ) (ψ : ∀ n, V n → ℝ) : Prop where
  decomp : ∀ n v ω, Y₀ n v ω = ∑ s, (ξ n s ω : ℂ) * a n v s ω (ξ n s ω) + G n v ω
  cancel : ∀ (n : ℕ) v ω, ∑ s, (((n : ℝ)⁻¹ : ℝ) : ℂ) * deriv (a n v s ω) (ξ n s ω) = -G n v ω
  at_entry : ∀ n v s ω, Y n v s ω (ξ n s ω) = Y₀ n v ω
  smooth_a : ∀ (k : ℕ) n v s ω, ContDiff ℝ k (a n v s ω)
  smooth_Y : ∀ (k : ℕ) n v s ω, ContDiff ℝ k (Y n v s ω)
  meas_ξ : ∀ n s, AEStronglyMeasurable (ξ n s) (μ n)
  meas_a : ∀ (k : ℕ) n v s,
    AEStronglyMeasurable (fun ω => iteratedDeriv k (a n v s ω) (ξ n s ω)) (μ n)
  meas_Y : ∀ (k : ℕ) n v s,
    AEStronglyMeasurable (fun ω => iteratedDeriv k (Y n v s ω) (ξ n s ω)) (μ n)
  meas_Y₀ : ∀ n v, AEStronglyMeasurable (Y₀ n v) (μ n)
  bdd_ξ : ∀ᶠ n : ℕ in atTop, ∀ s ω, |ξ n s ω| ≤ 1
  bdd : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    (∀ᶠ n : ℕ in atTop, (Fintype.card (St n) : ℝ) ≤ (n : ℝ) ^ C) ∧
    (∀ᶠ n : ℕ in atTop, ∀ v s ω, ∀ r ≤ k, ‖iteratedDeriv r (a n v s ω) (ξ n s ω)‖ ≤ (n : ℝ) ^ C) ∧
    (∀ᶠ n : ℕ in atTop, ∀ v s ω, ∀ r ≤ k, ‖iteratedDeriv r (Y n v s ω) (ξ n s ω)‖ ≤ (n : ℝ) ^ C) ∧
    (∀ᶠ n : ℕ in atTop, ∀ v ω, ‖Y₀ n v ω‖ ≤ (n : ℝ) ^ C) ∧
    ∀ᶠ n : ℕ in atTop, ∀ v, (n : ℝ) ^ (-C) ≤ ψ n v
  all_moments : ∀ k : ℕ, 1 ≤ k → ∀ n v, Integrable (fun ω => ‖Y₀ n v ω‖ ^ (2 * k)) (μ n)
  ψ_nonneg : ∀ n v, 0 ≤ ψ n v
  c_nonneg : ∀ k n, 0 ≤ c k n
  c_le : ∀ k n, c k n ≤ 1
  kp_one : ∀ n s, kp 1 n s = (n : ℝ)⁻¹
  kp_le : ∀ k, 2 ≤ k → ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ n s, |kp k n s| ≤ Ck * c k n
  second : SDom μ (fun n v ω => sgnS (n : ℝ)⁻¹ (fun s => a n v s ω (ξ n s ω))
    (fun s => deriv (Y n v s ω) (ξ n s ω))) (fun n v _ => ψ n v ^ 2)
  higher : ∀ (e k : ℕ) (he : 1 ≤ e), 2 ≤ k →
    ∀ κ ∈ piAntidiag (univ : Finset (Fin (2 * e))) k,
      SDom μ (famW he (fun n (_ : V n) => c k n)
        (fun n v s r ω => ‖iteratedDeriv r (a n v s ω) (ξ n s ω)‖)
        (fun n v s l ω => ‖iteratedDeriv l (Y n v s ω) (ξ n s ω)‖) κ)
        (fun n v _ => ψ n v ^ ((act κ).card + 1))
  remainder : ∀ (e : ℕ), 1 ≤ e → ∀ D : ℝ, 0 < D → ∃ l : ℕ, 1 ≤ l ∧ ∀ᶠ n : ℕ in atTop, ∀ v,
    ∑ s, ‖(∫ ω, (ξ n s ω : ℂ) * (a n v s ω (ξ n s ω) * Wpow e (Y n v s ω (ξ n s ω))) ∂(μ n)) -
      ∑ k ∈ Icc 1 l, ((kp k n s / k.factorial : ℝ) : ℂ) *
        ∫ ω, iteratedDeriv k (fun t => a n v s ω t * Wpow e (Y n v s ω t)) (ξ n s ω) ∂(μ n)‖ ≤
      (n : ℝ) ^ (-D)

variable {a Y : ∀ n, V n → St n → Ω n → ℝ → ℂ} {ξ : ∀ n, St n → Ω n → ℝ}
  {Y₀ G : ∀ n, V n → Ω n → ℂ} {kp : ℕ → ∀ n, St n → ℝ} {c : ℕ → ℕ → ℝ} {ψ : ∀ n, V n → ℝ}

omit [∀ n, IsProbabilityMeasure (μ n)] in
theorem StepData2.siteData (H : StepData2 μ a Y ξ Y₀ G kp c ψ) (k : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (h1 : ∀ᶠ n : ℕ in atTop, (Fintype.card (St n) : ℝ) ≤ (n : ℝ) ^ C)
    (h2 : ∀ᶠ n : ℕ in atTop, ∀ v ω, ‖Y₀ n v ω‖ ≤ (n : ℝ) ^ C) :
    SiteData μ (fun n (_ : V n) => c k n)
      (fun n v s r ω => ‖iteratedDeriv r (a n v s ω) (ξ n s ω)‖)
      (fun n v s l ω => ‖iteratedDeriv l (Y n v s ω) (ξ n s ω)‖) (fun n v ω => ‖Y₀ n v ω‖) C where
  C_nonneg := hC
  c_nonneg n _ := H.c_nonneg k n
  c_le n _ := H.c_le k n
  card := h1
  dA_nonneg _ _ _ _ _ := norm_nonneg _
  dY_nonneg _ _ _ _ _ := norm_nonneg _
  dA_meas n v s r := (H.meas_a r n v s).norm
  dY_meas n v s l := (H.meas_Y l n v s).norm
  Y_meas n v := (H.meas_Y₀ n v).norm
  Y_nonneg _ _ _ := norm_nonneg _
  dY_zero n v s ω := by rw [iteratedDeriv_zero, H.at_entry]
  Y_le := h2

/-- The recursive bound for one moment, for large `n`. -/
theorem StepData2.moment_le (H : StepData2 μ a Y ξ Y₀ G kp c ψ) {e : ℕ} (he : 1 ≤ e) {l : ℕ}
    (hl : 1 ≤ l) : ∀ᶠ n : ℕ in atTop, ∀ v, ∫ ω, ‖Y₀ n v ω‖ ^ (2 * e) ∂(μ n) ≤
      2 * e * ∫ ω, sgnS (n : ℝ)⁻¹ (fun s => a n v s ω (ξ n s ω))
        (fun s => deriv (Y n v s ω) (ξ n s ω)) * ‖Y₀ n v ω‖ ^ (2 * e - 2) ∂(μ n) +
      (∑ k ∈ Icc 2 l, ‖∑ s, ((kp k n s / k.factorial : ℝ) : ℂ) *
        ∫ ω, iteratedDeriv k (fun t => a n v s ω t * Wpow e (Y n v s ω t)) (ξ n s ω) ∂(μ n)‖) +
      ∑ s, ‖(∫ ω, (ξ n s ω : ℂ) * (a n v s ω (ξ n s ω) * Wpow e (Y n v s ω (ξ n s ω))) ∂(μ n)) -
        ∑ k ∈ Icc 1 l, ((kp k n s / k.factorial : ℝ) : ℂ) *
          ∫ ω, iteratedDeriv k (fun t => a n v s ω t * Wpow e (Y n v s ω t)) (ξ n s ω) ∂(μ n)‖ := by
  obtain ⟨C, hC, -, hA, hY, hY0, -⟩ := H.bdd 1
  filter_upwards [hA, hY, hY0, H.bdd_ξ] with n hA hY hY0 hξ v
  set M := (n : ℝ) ^ C
  have hM : 0 ≤ M := Real.rpow_nonneg (Nat.cast_nonneg n) _
  refine moment_split2_bdd (μ := μ n) (a := a n v) (Y := Y n v) (ξ := ξ n) (Y₀ := Y₀ n v)
    (G := G n v) (q := (n : ℝ)⁻¹) (kp := fun k s => kp k n s) (inv_nonneg.mpr (Nat.cast_nonneg n))
    he hl (H.kp_one n) (H.decomp n v) (H.cancel n v) (H.at_entry n v)
    (fun s ω => (H.smooth_a 1 n v s ω).differentiable (by simp))
    (fun s ω => (H.smooth_Y 1 n v s ω).differentiable (by simp)) (H.meas_ξ n) (fun s => ?_)
    (fun s => ?_) (fun s => ?_) (H.meas_Y₀ n v) hM hξ (fun s ω => ?_) (fun s ω => ?_)
    (fun s ω => ?_) (hY0 v)
  · simpa only [iteratedDeriv_zero] using H.meas_a 0 n v s
  · simpa only [iteratedDeriv_one] using H.meas_a 1 n v s
  · simpa only [iteratedDeriv_one] using H.meas_Y 1 n v s
  · simpa only [iteratedDeriv_zero] using hA v s ω 0 (by omega)
  · simpa only [iteratedDeriv_one] using hA v s ω 1 le_rfl
  · simpa only [iteratedDeriv_one] using hY v s ω 1 le_rfl

/-- **The moment argument with the signed first-order term**: `Y₀ ≺ ψ`. -/
theorem StepData2.dom (H : StepData2 μ a Y ξ Y₀ G kp c ψ) :
    SDom μ (fun n v ω => ‖Y₀ n v ω‖) (fun n v _ => ψ n v) := by
  refine moment_reduction H.ψ_nonneg H.all_moments fun e he => ?_
  obtain ⟨C0, hC0, card0, hA0, hY0, hYb, hψ0⟩ := H.bdd 1
  obtain ⟨l, hl, hrem⟩ := H.remainder e he (C0 * (2 * e : ℕ) + 1) (by positivity)
  let R : ∀ n, V n → ℝ := fun n v => ∑ j ∈ Icc 1 (2 * e),
    ψ n v ^ j * momNorm (μ n) (Y₀ n v) e ^ (2 * e - j) + ψ n v ^ (2 * e)
  have hP : ∀ n v, 0 ≤ momNorm (μ n) (Y₀ n v) e := fun n v =>
    Real.rpow_nonneg (integral_nonneg fun ω => by positivity) _
  have hS0 : ∀ n v, 0 ≤ ∑ j ∈ Icc 1 (2 * e),
      ψ n v ^ j * momNorm (μ n) (Y₀ n v) e ^ (2 * e - j) := fun n v =>
    sum_nonneg fun j _ => mul_nonneg (pow_nonneg (H.ψ_nonneg n v) _) (pow_nonneg (hP n v) _)
  have hR0 : ∀ n v, 0 ≤ R n v := fun n v =>
    add_nonneg (hS0 n v) (pow_nonneg (H.ψ_nonneg n v) _)
  have hSR : ∀ n v, ∑ j ∈ Icc 1 (2 * e),
      ψ n v ^ j * momNorm (μ n) (Y₀ n v) e ^ (2 * e - j) ≤ R n v := fun n v =>
    le_add_of_nonneg_right (pow_nonneg (H.ψ_nonneg n v) _)
  -- first term
  let W1 : ∀ n, V n → Ω n → ℝ := fun n v ω => sgnS (n : ℝ)⁻¹ (fun s => a n v s ω (ξ n s ω))
    (fun s => deriv (Y n v s ω) (ξ n s ω))
  have hW10 : ∀ n v ω, 0 ≤ W1 n v ω := fun n v ω => sgnS_nonneg _ _ _
  have t1 : DDom (fun n v => 2 * e * ∫ ω, W1 n v ω * ‖Y₀ n v ω‖ ^ (2 * e - 2) ∂(μ n)) R := by
    refine DDom.const_mul (by positivity) hR0 ((expectation_mul_pow (W := W1)
      (Y := fun n v ω => ‖Y₀ n v ω‖) (b := fun n v => ψ n v ^ 2) (g := fun n v => ψ n v ^ (2 * e))
      (C := C0 * (2 * e : ℕ) + 3 * C0 + 1) (by positivity) he (by omega) hW10
      (fun _ _ _ => norm_nonneg _) (fun n v => sq_nonneg _) (fun n v => ?_)
      (fun n v => (H.meas_Y₀ n v).norm) ?_ ?_ ?_ H.second).mono_right fun n v => ?_)
    · have h0 : ∀ s, AEStronglyMeasurable (fun ω => a n v s ω (ξ n s ω)) (μ n) := fun s => by
        simpa only [iteratedDeriv_zero] using H.meas_a 0 n v s
      have h1 : ∀ s, AEStronglyMeasurable (fun ω => deriv (Y n v s ω) (ξ n s ω)) (μ n) := fun s => by
        simpa only [iteratedDeriv_one] using H.meas_Y 1 n v s
      exact sgnS_meas h0 h1
    · filter_upwards [card0, hA0, hY0, eventually_one_le_natCast, eventually_ge_atTop 2]
        with n h1 h2 h3 hn hn2 v ω
      have hn0 : (0 : ℝ) < n := lt_of_lt_of_le one_pos hn
      have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      set M := (n : ℝ) ^ C0
      have hM : 0 ≤ M := (Real.rpow_pos_of_pos hn0 _).le
      have hq : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr hn0.le
      calc W1 n v ω ≤ 2 * ((n : ℝ)⁻¹ * ∑ s, ‖a n v s ω (ξ n s ω)‖ * ‖deriv (Y n v s ω) (ξ n s ω)‖) :=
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
      calc (n : ℝ) ^ (-(C0 * (2 * e : ℕ) + 3 * C0 + 1)) ≤ (n : ℝ) ^ (-C0 * (2 * e : ℕ)) :=
            Real.rpow_le_rpow_of_exponent_le hn (by linarith)
        _ = ((n : ℝ) ^ (-C0)) ^ (2 * e) := by rw [Real.rpow_mul hn0.le, Real.rpow_natCast]
        _ ≤ _ := pow_le_pow_left₀ (Real.rpow_pos_of_pos hn0 _).le (h v) _
    · refine add_le_add ?_ le_rfl
      exact single_le_sum (f := fun j => ψ n v ^ j * momNorm (μ n) (Y₀ n v) e ^ (2 * e - j))
        (fun j _ => mul_nonneg (pow_nonneg (H.ψ_nonneg n v) _) (pow_nonneg (hP n v) _))
        (mem_Icc.mpr ⟨by omega, by omega⟩ : 2 ∈ Icc 1 (2 * e))
  -- higher cumulants
  have t2 : DDom (fun n v => ∑ k ∈ Icc 2 l, ‖∑ s, ((kp k n s / k.factorial : ℝ) : ℂ) *
      ∫ ω, iteratedDeriv k (fun t => a n v s ω t * Wpow e (Y n v s ω t)) (ξ n s ω) ∂(μ n)‖) R := by
    refine DDom.finset_sum _ hR0 fun k hk => ?_
    have hk2 := (mem_Icc.mp hk).1
    obtain ⟨C, hC, h1, h2, h3, h4, h5⟩ := H.bdd k
    obtain ⟨Ck, hCk, hkp⟩ := H.kp_le k hk2
    have h := higher_cumulants_i (a := a) (Y := Y) (t₀ := ξ) (Y₀ := Y₀) (H.siteData k hC h1 h4) he
      H.at_entry (H.smooth_a k) (H.smooth_Y k) h2 h3 (kap := kp k) hCk (fun n _ s => hkp n s)
      H.ψ_nonneg h5 (H.higher e k he hk2)
    refine (h.mono_right fun n v => hSR n v).mono_left (Eventually.of_forall fun n v => le_of_eq ?_)
    simp only [Wpow, mul_assoc]
  -- the remainder
  have t3 : DDom (fun n v => ∑ s, ‖(∫ ω, (ξ n s ω : ℂ) *
      (a n v s ω (ξ n s ω) * Wpow e (Y n v s ω (ξ n s ω))) ∂(μ n)) -
      ∑ k ∈ Icc 1 l, ((kp k n s / k.factorial : ℝ) : ℂ) *
        ∫ ω, iteratedDeriv k (fun t => a n v s ω t * Wpow e (Y n v s ω t)) (ξ n s ω) ∂(μ n)‖) R := by
    intro ε hε
    filter_upwards [hrem, hψ0, eventually_one_le_natCast] with n h1 h2 hn v
    have hn0 : (0 : ℝ) < n := lt_of_lt_of_le one_pos hn
    have h3 : (n : ℝ) ^ (-(C0 * (2 * e : ℕ) + 1)) ≤ ψ n v ^ (2 * e) := by
      calc _ ≤ (n : ℝ) ^ (-C0 * (2 * e : ℕ)) := Real.rpow_le_rpow_of_exponent_le hn (by linarith)
        _ = ((n : ℝ) ^ (-C0)) ^ (2 * e) := by rw [Real.rpow_mul hn0.le, Real.rpow_natCast]
        _ ≤ _ := pow_le_pow_left₀ (Real.rpow_pos_of_pos hn0 _).le (h2 v) _
    calc _ ≤ ψ n v ^ (2 * e) := (h1 v).trans h3
      _ ≤ R n v := le_add_of_nonneg_left (hS0 n v)
      _ ≤ _ := le_mul_of_one_le_left (hR0 n v) (Real.one_le_rpow hn hε.le)
  intro ε hε
  filter_upwards [H.moment_le he hl, t1 (ε / 2) (by linarith), t2 (ε / 2) (by linarith),
    t3 (ε / 2) (by linarith), eventually_le_rpow 3 (half_pos hε), eventually_natCast_pos]
    with n h h1 h2 h3 hc hn0 v
  have e0 : momNorm (μ n) (Y₀ n v) e ^ (2 * e) = ∫ ω, ‖Y₀ n v ω‖ ^ (2 * e) ∂(μ n) := by
    unfold momNorm
    rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun ω => by positivity),
      inv_mul_cancel₀ (by positivity), Real.rpow_one]
  rw [e0]
  have h1' := h1 v
  calc _ ≤ _ := h v
    _ ≤ (n : ℝ) ^ (ε / 2) * R n v + (n : ℝ) ^ (ε / 2) * R n v + (n : ℝ) ^ (ε / 2) * R n v :=
        add_le_add (add_le_add h1' (h2 v)) (h3 v)
    _ = 3 * ((n : ℝ) ^ (ε / 2) * R n v) := by ring
    _ ≤ (n : ℝ) ^ (ε / 2) * ((n : ℝ) ^ (ε / 2) * R n v) :=
        mul_le_mul_of_nonneg_right hc (mul_nonneg (Real.rpow_pos_of_pos hn0 _).le (hR0 n v))
    _ = (n : ℝ) ^ ε * R n v := by rw [← mul_assoc, ← Real.rpow_add hn0, add_halves]

end Step

end AnisotropicLocalLaws
