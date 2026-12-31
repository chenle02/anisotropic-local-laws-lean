import AnisotropicLocalLaws.Probability.HigherCumulants

/-! # Moment bounds from cumulant recursions

`moment_split` bounds an even moment using cancellation, higher-order terms, and remainders.
`StepData` collects uniform hypotheses for a family of such estimates.
`StepData.dom` deduces stochastic domination by the comparison scale.
`self_improve` iterates a square-root improvement to obtain domination at the target scale.
-/

open MeasureTheory Filter Finset
open scoped BigOperators

namespace AnisotropicLocalLaws

/-! ### One probability space -/

section One
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- `Y^{e-1} conj(Y)^e`. -/
noncomputable def Wpow (e : ℕ) (w : ℂ) : ℂ := w ^ (e - 1) * (starRingEnd ℂ w) ^ e

theorem mul_Wpow {e : ℕ} (he : 1 ≤ e) (w : ℂ) : w * Wpow e w = ((‖w‖ ^ (2 * e) : ℝ) : ℂ) := by
  obtain ⟨m, rfl⟩ : ∃ m, e = m + 1 := ⟨e - 1, by omega⟩
  unfold Wpow
  rw [Nat.add_sub_cancel, ← mul_assoc, ← pow_succ', ← mul_pow, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, pow_mul]
  push_cast
  rfl

/-- The derivative of `Wpow e Y` when `Y` has derivative `w'`. -/
noncomputable def dWpow (e : ℕ) (w w' : ℂ) : ℂ :=
  ((e - 1 : ℕ) : ℂ) * w ^ (e - 1 - 1) * w' * (starRingEnd ℂ w) ^ e +
    w ^ (e - 1) * ((e : ℂ) * (starRingEnd ℂ w) ^ (e - 1) * starRingEnd ℂ w')

theorem Wpow_deriv {Y : ℝ → ℂ} {Y' : ℂ} {t : ℝ} (hY : HasDerivAt Y Y' t) {e : ℕ} (he : 1 ≤ e) :
    HasDerivAt (fun r => Wpow e (Y r)) (dWpow e (Y t) Y') t ∧
      ‖dWpow e (Y t) Y'‖ ≤ 2 * e * (‖Y'‖ * ‖Y t‖ ^ (2 * e - 2)) := by
  have hc : HasDerivAt (fun r => starRingEnd ℂ (Y r)) (starRingEnd ℂ Y') t :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t hY
  refine ⟨(hY.fun_pow (e - 1)).fun_mul (hc.fun_pow e), ?_⟩
  unfold dWpow
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, norm_pow, Complex.norm_natCast, RCLike.norm_conj]
  have hp : 0 ≤ ‖Y'‖ * ‖Y t‖ ^ (2 * e - 2) := by positivity
  have h1 : ((e - 1 : ℕ) : ℝ) * ‖Y t‖ ^ (e - 1 - 1) * ‖Y'‖ * ‖Y t‖ ^ e ≤
      e * (‖Y'‖ * ‖Y t‖ ^ (2 * e - 2)) := by
    rcases eq_or_lt_of_le he with h | h
    · subst h; simp
    · have hx : ‖Y t‖ ^ (2 * e - 2) = ‖Y t‖ ^ (e - 1 - 1) * ‖Y t‖ ^ e := by
        rw [← pow_add]; congr 1; omega
      have hle : ((e - 1 : ℕ) : ℝ) ≤ e := by exact_mod_cast Nat.sub_le e 1
      calc _ = ((e - 1 : ℕ) : ℝ) * (‖Y'‖ * ‖Y t‖ ^ (2 * e - 2)) := by rw [hx]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hle hp
  have h2 : ‖Y t‖ ^ (e - 1) * ((e : ℝ) * ‖Y t‖ ^ (e - 1) * ‖Y'‖) =
      e * (‖Y'‖ * ‖Y t‖ ^ (2 * e - 2)) := by
    have hx : ‖Y t‖ ^ (2 * e - 2) = ‖Y t‖ ^ (e - 1) * ‖Y t‖ ^ (e - 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hx]; ring
  linarith

variable {St : Type*} [Fintype St]

/-- **The exact moment identity**, as a bound: the self-energy `G` cancels against the
second-cumulant term in which the derivative falls on `a_s`. -/
theorem moment_split {a Y : St → Ω → ℝ → ℂ} {ξ : St → Ω → ℝ} {Y₀ G : Ω → ℂ} {q : ℝ} (hq : 0 ≤ q)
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
    (hI5 : ∀ s, Integrable (fun ω => ‖a s ω (ξ s ω)‖ * ‖deriv (Y s ω) (ξ s ω)‖ *
      ‖Y₀ ω‖ ^ (2 * e - 2)) μ) :
    ∫ ω, ‖Y₀ ω‖ ^ (2 * e) ∂μ ≤
      2 * e * ∫ ω, (q * ∑ s, ‖a s ω (ξ s ω)‖ * ‖deriv (Y s ω) (ξ s ω)‖) *
        ‖Y₀ ω‖ ^ (2 * e - 2) ∂μ +
      (∑ k ∈ Icc 2 l, ‖∑ s, ((kp k s / k.factorial : ℝ) : ℂ) *
        ∫ ω, iteratedDeriv k (fun t => a s ω t * Wpow e (Y s ω t)) (ξ s ω) ∂μ‖) +
      ∑ s, ‖(∫ ω, (ξ s ω : ℂ) * (a s ω (ξ s ω) * Wpow e (Y s ω (ξ s ω))) ∂μ) -
        ∑ k ∈ Icc 1 l, ((kp k s / k.factorial : ℝ) : ℂ) *
          ∫ ω, iteratedDeriv k (fun t => a s ω t * Wpow e (Y s ω t)) (ξ s ω) ∂μ‖ := by
  classical
  -- the derivative of the product
  let W' : St → Ω → ℂ := fun s ω => dWpow e (Y s ω (ξ s ω)) (deriv (Y s ω) (ξ s ω))
  have hWW := fun s ω => Wpow_deriv ((hY s ω).differentiableAt.hasDerivAt (x := ξ s ω)) he
  have hW' : ∀ s ω, HasDerivAt (fun r => Wpow e (Y s ω r)) (W' s ω) (ξ s ω) := fun s ω => (hWW s ω).1
  have hWb : ∀ s ω, ‖W' s ω‖ ≤ 2 * e * (‖deriv (Y s ω) (ξ s ω)‖ *
      ‖Y s ω (ξ s ω)‖ ^ (2 * e - 2)) := fun s ω => (hWW s ω).2
  have hd : ∀ s ω, deriv (fun t => a s ω t * Wpow e (Y s ω t)) (ξ s ω) =
      deriv (a s ω) (ξ s ω) * Wpow e (Y₀ ω) + a s ω (ξ s ω) * W' s ω := fun s ω => by
    rw [(((ha s ω).differentiableAt.hasDerivAt (x := ξ s ω)).fun_mul (hW' s ω)).deriv, hY₀]
  have hI6 : ∀ s, Integrable (fun ω => a s ω (ξ s ω) * W' s ω) μ := fun s => by
    refine ((hI4 s).sub (hI3 s)).congr (Eventually.of_forall fun ω => ?_)
    simp only [Pi.sub_apply, hd]; ring
  set T : ℕ → St → ℂ := fun k s => ((kp k s / k.factorial : ℝ) : ℂ) *
    ∫ ω, iteratedDeriv k (fun t => a s ω t * Wpow e (Y s ω t)) (ξ s ω) ∂μ with hT
  set X : St → ℂ := fun s => ∫ ω, (ξ s ω : ℂ) * (a s ω (ξ s ω) * Wpow e (Y s ω (ξ s ω))) ∂μ with hX
  -- the moment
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
  -- the second cumulant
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
      2 * e * ∫ ω, (q * ∑ s, ‖a s ω (ξ s ω)‖ * ‖deriv (Y s ω) (ξ s ω)‖) *
        ‖Y₀ ω‖ ^ (2 * e - 2) ∂μ := by
    have e2 : ∫ ω, (q * ∑ s, ‖a s ω (ξ s ω)‖ * ‖deriv (Y s ω) (ξ s ω)‖) *
        ‖Y₀ ω‖ ^ (2 * e - 2) ∂μ = ∑ s, q * ∫ ω, ‖a s ω (ξ s ω)‖ * ‖deriv (Y s ω) (ξ s ω)‖ *
          ‖Y₀ ω‖ ^ (2 * e - 2) ∂μ := by
      simp only [← integral_const_mul]
      rw [← integral_finsetSum _ fun s _ => (hI5 s).const_mul _]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only
      rw [mul_sum, sum_mul]
      exact sum_congr rfl fun s _ => by ring
    rw [e2, mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun s _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq, mul_left_comm (2 * (e : ℝ)) q]
    refine mul_le_mul_of_nonneg_left ?_ hq
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le ((hI5 s).const_mul _) (Eventually.of_forall fun ω => ?_)
    rw [norm_mul]
    have := hWb s ω
    rw [hY₀] at this
    calc _ ≤ ‖a s ω (ξ s ω)‖ * (2 * e * (‖deriv (Y s ω) (ξ s ω)‖ * ‖Y₀ ω‖ ^ (2 * e - 2))) :=
          mul_le_mul_of_nonneg_left this (norm_nonneg _)
      _ = _ := by ring
  have hn0 : 0 ≤ ∫ ω, ‖Y₀ ω‖ ^ (2 * e) ∂μ := integral_nonneg fun ω => by positivity
  calc ∫ ω, ‖Y₀ ω‖ ^ (2 * e) ∂μ = ‖((∫ ω, ‖Y₀ ω‖ ^ (2 * e) ∂μ : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg hn0]
    _ ≤ _ := by
        rw [h2]
        exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h3
          (norm_sum_le _ _))) (norm_sum_le _ _))

theorem Wpow_norm {e : ℕ} (he : 1 ≤ e) (w : ℂ) : ‖Wpow e w‖ = ‖w‖ ^ (2 * e - 1) := by
  rw [Wpow, norm_mul, norm_pow, norm_pow, RCLike.norm_conj, ← pow_add]
  congr 1; omega

theorem Wpow_continuous (e : ℕ) : Continuous (Wpow e) :=
  (continuous_id.pow _).mul ((Complex.continuous_conj).pow _)

theorem dWpow_continuous (e : ℕ) : Continuous fun w : ℂ × ℂ => dWpow e w.1 w.2 := by
  unfold dWpow
  have h1 : Continuous fun w : ℂ × ℂ => starRingEnd ℂ w.1 :=
    Complex.continuous_conj.comp continuous_fst
  have h2 : Continuous fun w : ℂ × ℂ => starRingEnd ℂ w.2 :=
    Complex.continuous_conj.comp continuous_snd
  exact (((continuous_const.mul (continuous_fst.pow _)).mul continuous_snd).mul (h1.pow _)).add
    ((continuous_fst.pow _).mul ((continuous_const.mul (h1.pow _)).mul h2))

theorem dWpow_meas (e : ℕ) {f g : Ω → ℂ} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) : AEStronglyMeasurable (fun ω => dWpow e (f ω) (g ω)) μ :=
  Continuous.comp_aestronglyMeasurable (g := fun w : ℂ × ℂ => dWpow e w.1 w.2)
    (f := fun ω => (f ω, g ω)) (dWpow_continuous e) (hf.prodMk hg)

/-- `moment_split` for bounded measurable data. -/
theorem moment_split_bdd [IsFiniteMeasure μ] {a Y : St → Ω → ℝ → ℂ} {ξ : St → Ω → ℝ} {Y₀ G : Ω → ℂ}
    {q : ℝ} (hq : 0 ≤ q) {e : ℕ} (he : 1 ≤ e) {l : ℕ} (hl : 1 ≤ l) {kp : ℕ → St → ℝ}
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
      2 * e * ∫ ω, (q * ∑ s, ‖a s ω (ξ s ω)‖ * ‖deriv (Y s ω) (ξ s ω)‖) *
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
  refine moment_split hq he hl hk1 hid hcan hY₀ da dy (fun s => ?_) ?_ I3 (fun s => ?_) (fun s => ?_)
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
  · refine Integrable.of_bound (((ma0 s).norm.mul (my1 s).norm).mul ((my).norm.pow _))
      (M * M * M ^ (2 * e - 2)) (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul (mul_le_mul (a0 s ω) (y1 s ω) (norm_nonneg _) hM)
      (pow_le_pow_left₀ (norm_nonneg _) (hY0 ω) _) (by positivity) (mul_nonneg hM hM)

end One

/-! ### The recursion for a family -/

section Step
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {V St : ℕ → Type*} [∀ n, Fintype (St n)]

/-- Uniform decomposition, cancellation, regularity, moment, and remainder
conditions for an abstract expansion. The weights `kp` have second-order
normalization and higher-order bounds controlled by `c`. -/
structure StepData (μ : ∀ n, Measure (Ω n)) (a Y : ∀ n, V n → St n → Ω n → ℝ → ℂ)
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
  second : SDom μ (fun n v ω => (n : ℝ)⁻¹ * ∑ s, ‖iteratedDeriv 0 (a n v s ω) (ξ n s ω)‖ *
    ‖iteratedDeriv 1 (Y n v s ω) (ξ n s ω)‖) (fun n v _ => ψ n v ^ 2)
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
theorem StepData.siteData (H : StepData μ a Y ξ Y₀ G kp c ψ) (k : ℕ) {C : ℝ} (hC : 0 ≤ C)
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
theorem StepData.moment_le (H : StepData μ a Y ξ Y₀ G kp c ψ) {e : ℕ} (he : 1 ≤ e) {l : ℕ}
    (hl : 1 ≤ l) : ∀ᶠ n : ℕ in atTop, ∀ v, ∫ ω, ‖Y₀ n v ω‖ ^ (2 * e) ∂(μ n) ≤
      2 * e * ∫ ω, ((n : ℝ)⁻¹ * ∑ s, ‖a n v s ω (ξ n s ω)‖ *
        ‖deriv (Y n v s ω) (ξ n s ω)‖) * ‖Y₀ n v ω‖ ^ (2 * e - 2) ∂(μ n) +
      (∑ k ∈ Icc 2 l, ‖∑ s, ((kp k n s / k.factorial : ℝ) : ℂ) *
        ∫ ω, iteratedDeriv k (fun t => a n v s ω t * Wpow e (Y n v s ω t)) (ξ n s ω) ∂(μ n)‖) +
      ∑ s, ‖(∫ ω, (ξ n s ω : ℂ) * (a n v s ω (ξ n s ω) * Wpow e (Y n v s ω (ξ n s ω))) ∂(μ n)) -
        ∑ k ∈ Icc 1 l, ((kp k n s / k.factorial : ℝ) : ℂ) *
          ∫ ω, iteratedDeriv k (fun t => a n v s ω t * Wpow e (Y n v s ω t)) (ξ n s ω) ∂(μ n)‖ := by
  obtain ⟨C, hC, -, hA, hY, hY0, -⟩ := H.bdd 1
  filter_upwards [hA, hY, hY0, H.bdd_ξ] with n hA hY hY0 hξ v
  set M := (n : ℝ) ^ C
  have hM : 0 ≤ M := Real.rpow_nonneg (Nat.cast_nonneg n) _
  refine moment_split_bdd (μ := μ n) (a := a n v) (Y := Y n v) (ξ := ξ n) (Y₀ := Y₀ n v)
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

/-- **The moment argument**: `Y₀ ≺ ψ`. -/
theorem StepData.dom (H : StepData μ a Y ξ Y₀ G kp c ψ) :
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
  let W1 : ∀ n, V n → Ω n → ℝ := fun n v ω => (n : ℝ)⁻¹ *
    ∑ s, ‖iteratedDeriv 0 (a n v s ω) (ξ n s ω)‖ * ‖iteratedDeriv 1 (Y n v s ω) (ξ n s ω)‖
  have hW10 : ∀ n v ω, 0 ≤ W1 n v ω := fun n v ω =>
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (sum_nonneg fun s _ => by positivity)
  have t1 : DDom (fun n v => 2 * e * ∫ ω, W1 n v ω * ‖Y₀ n v ω‖ ^ (2 * e - 2) ∂(μ n)) R := by
    refine DDom.const_mul (by positivity) hR0 ((expectation_mul_pow (W := W1)
      (Y := fun n v ω => ‖Y₀ n v ω‖) (b := fun n v => ψ n v ^ 2) (g := fun n v => ψ n v ^ (2 * e))
      (C := C0 * (2 * e : ℕ) + 3 * C0) (by positivity) he (by omega) hW10
      (fun _ _ _ => norm_nonneg _) (fun n v => sq_nonneg _) (fun n v => ?_)
      (fun n v => (H.meas_Y₀ n v).norm) ?_ ?_ ?_ H.second).mono_right fun n v => ?_)
    · exact aestronglyMeasurable_const.mul (Finset.aestronglyMeasurable_fun_sum _ fun s _ =>
        (H.meas_a 0 n v s).norm.mul (H.meas_Y 1 n v s).norm)
    · filter_upwards [card0, hA0, hY0, eventually_one_le_natCast] with n h1 h2 h3 hn v ω
      have hn0 : (0 : ℝ) < n := lt_of_lt_of_le one_pos hn
      set M := (n : ℝ) ^ C0
      have hM : 0 ≤ M := (Real.rpow_pos_of_pos hn0 _).le
      calc W1 n v ω ≤ 1 * ∑ _s : St n, M * M := by
            refine mul_le_mul (inv_le_one_of_one_le₀ hn) (sum_le_sum fun s _ =>
              mul_le_mul (h2 v s ω 0 (by omega)) (h3 v s ω 1 le_rfl) (norm_nonneg _) hM)
              (sum_nonneg fun s _ => by positivity) zero_le_one
        _ = Fintype.card (St n) * (M * M) := by simp
        _ ≤ M * (M * M) := mul_le_mul_of_nonneg_right h1 (mul_nonneg hM hM)
        _ = (n : ℝ) ^ (3 * C0) := by
            rw [show 3 * C0 = C0 + (C0 + C0) by ring, Real.rpow_add hn0, Real.rpow_add hn0]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn (le_add_of_nonneg_left (by positivity))
    · filter_upwards [hYb, eventually_one_le_natCast] with n h hn v ω
      refine (h v ω).trans (Real.rpow_le_rpow_of_exponent_le hn ?_)
      have : 0 ≤ C0 * ((2 * e : ℕ) : ℝ) := by positivity
      linarith
    · filter_upwards [hψ0, eventually_one_le_natCast] with n h hn v
      have hn0 : (0 : ℝ) < n := lt_of_lt_of_le one_pos hn
      calc (n : ℝ) ^ (-(C0 * (2 * e : ℕ) + 3 * C0)) ≤ (n : ℝ) ^ (-C0 * (2 * e : ℕ)) :=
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
  simp only [W1, iteratedDeriv_zero, iteratedDeriv_one] at h1'
  calc _ ≤ _ := h v
    _ ≤ (n : ℝ) ^ (ε / 2) * R n v + (n : ℝ) ^ (ε / 2) * R n v + (n : ℝ) ^ (ε / 2) * R n v :=
        add_le_add (add_le_add h1' (h2 v)) (h3 v)
    _ = 3 * ((n : ℝ) ^ (ε / 2) * R n v) := by ring
    _ ≤ (n : ℝ) ^ (ε / 2) * ((n : ℝ) ^ (ε / 2) * R n v) :=
        mul_le_mul_of_nonneg_right hc (mul_nonneg (Real.rpow_pos_of_pos hn0 _).le (hR0 n v))
    _ = (n : ℝ) ^ ε * R n v := by rw [← mul_assoc, ← Real.rpow_add hn0, add_halves]

end Step

/-! ### The iteration -/

section Iterate
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {V U : ℕ → Type*}

/-- **The iteration.** If `X ≺ λ` with `Ξ ≤ λ ≤ n^{C}` always implies `X ≺ (Ξλ)^{1/2}`, and
`X ≺ λ₀` for one such `λ₀`, then `X ≺ Ξ`. Here `Ξ ≥ n^{-C}`, and `Ξ, λ` depend on `f v` only. -/
theorem self_improve {X : ∀ n, V n → Ω n → ℝ} (f : ∀ n, V n → U n) {Xi : ∀ n, U n → ℝ} {C : ℝ}
    (hXpos : ∀ n v, 0 ≤ Xi n v)
    (hXlow : ∀ᶠ n : ℕ in atTop, ∀ v, (n : ℝ) ^ (-C) ≤ Xi n v)
    (step : ∀ lam : ∀ n, U n → ℝ, (∀ n v, Xi n v ≤ lam n v) →
      (∀ᶠ n : ℕ in atTop, ∀ v, lam n v ≤ (n : ℝ) ^ C) →
      SDom μ X (fun n v _ => lam n (f n v)) → SDom μ X (fun n v _ => √(Xi n (f n v) * lam n (f n v))))
    {lam0 : ∀ n, U n → ℝ} (h0 : ∀ n v, Xi n v ≤ lam0 n v)
    (h0C : ∀ᶠ n : ℕ in atTop, ∀ v, lam0 n v ≤ (n : ℝ) ^ C)
    (hstart : SDom μ X (fun n v _ => lam0 n (f n v))) : SDom μ X (fun n v _ => Xi n (f n v)) := by
  -- after `j` steps
  have key : ∀ j : ℕ, ∃ lam : ∀ n, U n → ℝ, (∀ n v, Xi n v ≤ lam n v) ∧
      (∀ᶠ n : ℕ in atTop, ∀ v, lam n v ≤ (n : ℝ) ^ C) ∧ SDom μ X (fun n v _ => lam n (f n v)) ∧
      ∀ᶠ n : ℕ in atTop, ∀ v, lam n v ≤ (n : ℝ) ^ (2 * C / 2 ^ j) * Xi n v := by
    intro j
    induction j with
    | zero =>
      refine ⟨lam0, h0, h0C, hstart, ?_⟩
      filter_upwards [h0C, hXlow, eventually_natCast_pos] with n h1 h2 hn v
      have e : (n : ℝ) ^ (2 * C / 2 ^ 0) = (n : ℝ) ^ C * (n : ℝ) ^ C := by
        rw [← Real.rpow_add hn]; congr 1; ring
      have e2 : (n : ℝ) ^ C * (n : ℝ) ^ (-C) = 1 := by
        rw [← Real.rpow_add hn, add_neg_cancel, Real.rpow_zero]
      have h3 : 0 ≤ (n : ℝ) ^ C := (Real.rpow_pos_of_pos hn _).le
      calc lam0 n v ≤ (n : ℝ) ^ C := h1 v
        _ = (n : ℝ) ^ C * ((n : ℝ) ^ C * (n : ℝ) ^ (-C)) := by rw [e2, mul_one]
        _ ≤ (n : ℝ) ^ C * ((n : ℝ) ^ C * Xi n v) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h2 v) h3) h3
        _ = _ := by rw [e]; ring
    | succ j ih =>
      obtain ⟨lam, hl1, hl2, hl3, hl4⟩ := ih
      have hs : ∀ n v, √(Xi n v * lam n v) ≤ lam n v := fun n v => by
        have hl : 0 ≤ lam n v := (hXpos n v).trans (hl1 n v)
        refine Real.sqrt_le_iff.mpr ⟨hl, ?_⟩
        rw [pow_two]; exact mul_le_mul_of_nonneg_right (hl1 n v) hl
      refine ⟨fun n v => √(Xi n v * lam n v), fun n v => ?_, ?_, step lam hl1 hl2 hl3, ?_⟩
      · refine Real.le_sqrt_of_sq_le ?_
        rw [pow_two]; exact mul_le_mul_of_nonneg_left (hl1 n v) (hXpos n v)
      · filter_upwards [hl2] with n h v using (hs n v).trans (h v)
      · filter_upwards [hl4, eventually_natCast_pos] with n h hn v
        have hX := (hXpos n v)
        have hp : 0 ≤ (n : ℝ) ^ (2 * C / 2 ^ (j + 1)) := (Real.rpow_pos_of_pos hn _).le
        refine Real.sqrt_le_iff.mpr ⟨mul_nonneg hp hX, ?_⟩
        have e : ((n : ℝ) ^ (2 * C / 2 ^ (j + 1))) ^ 2 = (n : ℝ) ^ (2 * C / 2 ^ j) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]
          congr 1; push_cast; rw [pow_succ]; field_simp
        calc Xi n v * lam n v ≤ Xi n v * ((n : ℝ) ^ (2 * C / 2 ^ j) * Xi n v) :=
              mul_le_mul_of_nonneg_left (h v) hX
          _ = _ := by rw [mul_pow, e]; ring
  intro ε hε D hD
  obtain ⟨j, hj⟩ : ∃ j : ℕ, 2 * C / 2 ^ j ≤ ε / 2 := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (2 * C / (ε / 2)) (one_lt_two (α := ℝ))
    refine ⟨j, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by linarith)] at hj
    linarith
  obtain ⟨lam, -, -, h3, h4⟩ := key j
  filter_upwards [h3 (ε / 2) (by linarith) D hD, h4, eventually_one_le_natCast] with n h5 h6 hn v
  refine le_trans ?_ (h5 v)
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le one_pos hn
  refine measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  refine lt_of_le_of_lt ?_ hω
  have hp : 0 ≤ (n : ℝ) ^ (ε / 2) := (Real.rpow_pos_of_pos hn0 _).le
  calc (n : ℝ) ^ (ε / 2) * lam n (f n v)
      ≤ (n : ℝ) ^ (ε / 2) * ((n : ℝ) ^ (2 * C / 2 ^ j) * Xi n (f n v)) :=
        mul_le_mul_of_nonneg_left (h6 (f n v)) hp
    _ ≤ (n : ℝ) ^ (ε / 2) * ((n : ℝ) ^ (ε / 2) * Xi n (f n v)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le hn hj) (hXpos n (f n v))) hp
    _ = (n : ℝ) ^ ε * Xi n (f n v) := by
        rw [← mul_assoc, ← Real.rpow_add hn0]; congr 2; ring

end Iterate

end AnisotropicLocalLaws
