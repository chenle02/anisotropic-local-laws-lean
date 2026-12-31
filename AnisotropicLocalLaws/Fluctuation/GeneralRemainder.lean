import AnisotropicLocalLaws.Fluctuation.Remainder

/-! # Remainders for smooth families under entry replacement

`LineEnv` collects truncated-entry, resolvent, and scale bounds.
`FamGrowth` specifies derivative growth under replacement of one entry.
`LineEnv.site_remainder` bounds a single remainder by a threshold and its failure probability.
For `D > 0` and each fixed order `ℓ > 4 (N0 + D + 4) / cχ + 1`, `LineEnv.remainder_of_lt` gives
`∑_{μ,i} |ℛ| ≤ n^{-D}` eventually, uniformly in `v`.
-/

open MeasureTheory Filter Finset ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section Gen
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {V : ℕ → Type*} {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {zz : ∀ n, V n → ℂ} {w : ∀ n, V n → ℝ} {χ : ℕ → ℝ} {C4 cχ : ℝ}

/-- Truncated entries, symmetric deterministic matrices, positive spectral
heights, polynomial site and resolvent bounds, and a site scale `w ≥ 1`
with stochastic resolvent control and eventual decay of `w χ`. -/
structure LineEnv (μ : ∀ n, Measure (Ω n)) (p : ℕ → ℕ) (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (A : ∀ n, Matrix (Fin n) (Fin n) ℝ) (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ)
    (zz : ∀ n, V n → ℂ) (w : ∀ n, V n → ℝ) (χ : ℕ → ℝ) (C4 cχ : ℝ) : Prop where
  ent : Entries μ p Z χ C4 cχ
  symm_B : ∀ n, (B n)ᵀ = B n
  symm_A : ∀ n, (A n)ᵀ = A n
  im_z : ∀ n v, 0 < (zz n v).im
  one_le_w : ∀ n v, 1 ≤ w n v
  small : ∀ᶠ n : ℕ in atTop, ∀ v, w n v * χ n ≤ (n : ℝ) ^ (-cχ)
  beta : SDom μ (U := fun n => V n × Sx p n)
    (fun n u ω => beta2 (Jmat (B n) (A n) (zz n u.1) (Z n ω)) u.2.1 u.2.2) (fun n u _ => w n u.1)
  card : ∀ᶠ n : ℕ in atTop, (Fintype.card (Sx p n) : ℝ) ≤ (n : ℝ) ^ (3 : ℝ)
  norm_J : ∀ᶠ n : ℕ in atTop, ∀ (v : V n) (M : Matrix (Fin n) (Fin (p n)) ℝ),
    (∀ a b, |M a b| ≤ 1) → ‖Jmat (B n) (A n) (zz n v) M‖ ≤ (n : ℝ) ^ 6

/-- Each derivative in the entry `s` costs one factor `b ≥ β₂`, with the crude size `n^{N₀}`. -/
def FamGrowth (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ) (A : ∀ n, Matrix (Fin n) (Fin n) ℝ)
    (zz : ∀ n, V n → ℂ) (G : ∀ n, V n → Sx p n → Matrix (Fin n) (Fin (p n)) ℝ → ℂ)
    (c : ℕ → ℝ) (N0 : ℕ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ (v : V n) (s : Sx p n) (M : Matrix (Fin n) (Fin (p n)) ℝ),
    (∀ a b, |M a b| ≤ 1) → ∀ b : ℝ, 1 ≤ b → beta2 (Jmat (B n) (A n) (zz n v) M) s.1 s.2 ≤ b →
      Growth (fun r => G n v s (replaceRealEntry M s.1 s.2 r)) (M s.1 s.2) b ((n : ℝ) ^ N0) c

variable {G : ∀ n, V n → Sx p n → Matrix (Fin n) (Fin (p n)) ℝ → ℂ} {c : ℕ → ℝ} {N0 : ℕ}

/-- Crude bounds on all derivatives along an entry, `b = n⁷`. -/
theorem LineEnv.crude (H : LineEnv μ p B A Z zz w χ C4 cχ) (hG : FamGrowth B A zz G c N0) :
    ∀ᶠ n : ℕ in atTop, ∀ (v : V n) (s : Sx p n) (ω : Ω n) (t : ℝ), |t| ≤ 1 → ∀ k,
      ‖iteratedDeriv k (fun r => G n v s (replaceRealEntry (Z n ω) s.1 s.2 r)) t‖ ≤
        c k * ((n : ℝ) ^ 7) ^ k * (n : ℝ) ^ N0 := by
  filter_upwards [hG, H.norm_J, eventually_ge_atTop 16] with n hg hJ hn v s ω t ht k
  have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨h1, h2⟩ := replace_facts (Z n ω) (H.ent.abs_le_one n ω) s ht
  have hb : beta2 (Jmat (B n) (A n) (zz n v) (replaceRealEntry (Z n ω) s.1 s.2 t)) s.1 s.2 ≤
      (n : ℝ) ^ 7 := by
    refine (beta2_le_norm _ _ _).trans ?_
    calc _ ≤ (n : ℝ) * (n : ℝ) ^ 6 := mul_le_mul hn' (hJ v _ h1) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have g := hg v s _ h1 _ (one_le_pow₀ (by linarith)) hb
  rw [replaceRealEntry_at, h2 (G n v s)] at g
  exact g.2 k

/-- The better bound along the entry when `b` is small. -/
theorem LineEnv.fine (H : LineEnv μ p B A Z zz w χ C4 cχ) (hG : FamGrowth B A zz G c N0) :
    ∀ᶠ n : ℕ in atTop, ∀ (v : V n) (s : Sx p n) (ω : Ω n) (T : ℝ), 1 ≤ 2 * T →
      8 * χ n * T ≤ 1 → beta2 (Jmat (B n) (A n) (zz n v) (Z n ω)) s.1 s.2 ≤ T →
      ∀ t, |t| ≤ χ n → ∀ k, ‖iteratedDeriv k
        (fun r => G n v s (replaceRealEntry (Z n ω) s.1 s.2 r)) t‖ ≤
          c k * (2 * T) ^ k * (n : ℝ) ^ N0 := by
  filter_upwards [hG] with n hg v s ω T hT1 hT hβ t ht k
  have hχ := H.ent.χ_nonneg n
  obtain ⟨h1, h2⟩ := replace_facts (Z n ω) (H.ent.abs_le_one n ω) s (ht.trans (H.ent.le_one n))
  have hb0 := beta2_nonneg (Jmat (B n) (A n) (zz n v) (Z n ω)) s.1 s.2
  have hd : |t - Z n ω s.1 s.2| ≤ 2 * χ n := by
    have := (H.ent.law n s.1 s.2).bdd ω
    exact (abs_sub _ _).trans (by linarith)
  have hl := beta2_line (H.symm_B n) (H.symm_A n) (H.im_z n v) (Z n ω) s.1 s.2 t (by
    calc _ ≤ 4 * (2 * χ n) * T := by gcongr
      _ ≤ 1 := by linarith)
  have g := hg v s _ h1 _ hT1 (hl.trans (by linarith))
  rw [replaceRealEntry_at, h2 (G n v s)] at g
  exact g.2 k

variable [∀ n, IsProbabilityMeasure (μ n)]

/-- One site: the remainder in terms of `T` and the probability that `b > T`. -/
theorem LineEnv.site_remainder (H : LineEnv μ p B A Z zz w χ C4 cχ) (hX : CumExp μ p Z χ)
    (hG : FamGrowth B A zz G c N0) (hc : ∀ k, 0 ≤ c k)
    (hS : ∀ n v s, ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞)) (G n v s)) (l : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (v : V n) (s : Sx p n) (T : ℝ), 1 ≤ 2 * T → 8 * χ n * T ≤ 1 →
      ‖(∫ ω, (Z n ω s.1 s.2 : ℂ) * G n v s (Z n ω) ∂(μ n)) - ∑ k ∈ Icc 1 l,
        ((kpZ μ Z k n s / k.factorial : ℝ) : ℂ) * ∫ ω, iteratedDeriv k
          (fun r => G n v s (replaceRealEntry (Z n ω) s.1 s.2 r)) (Z n ω s.1 s.2) ∂(μ n)‖ ≤
      PowerCounting.hkrConst l * χ n ^ (l + 1) *
        (c (l + 1) * (n : ℝ) ^ N0 * ((2 * T) ^ (l + 1) +
          (μ n).real {ω | T < beta2 (Jmat (B n) (A n) (zz n v) (Z n ω)) s.1 s.2} *
            ((n : ℝ) ^ 7) ^ (l + 1))) := by
  filter_upwards [H.crude hG, H.fine hG] with n hC hF v s T hT1 hT
  have E := H.ent
  have hχ := E.χ_nonneg n
  have hH := hS n v s
  set N1 := (n : ℝ) ^ N0 with hN1
  have hN : 0 ≤ N1 := by positivity
  let R : Ω n → Sx p n → ℝ := fun ω => dropE (Z n ω) s
  let g : (Sx p n → ℝ) → ℝ → ℂ := fun r t => G n v s (replaceRealEntry (matOf r) s.1 s.2 t)
  have hg : ∀ ω, g (R ω) = fun t => G n v s (replaceRealEntry (Z n ω) s.1 s.2 t) :=
    fun ω => funext fun t => by simp only [g, R, replace_dropE]
  let bad : Set (Ω n) := {ω | T < beta2 (Jmat (B n) (A n) (zz n v) (Z n ω)) s.1 s.2}
  have hbm : MeasurableSet bad := measurableSet_lt measurable_const
    (measurable_of_matrix (E.meas n) (beta2_continuous (H.symm_B n) (H.symm_A n) (H.im_z n v) s))
  let M : Ω n → ℝ := fun ω => c (l + 1) * N1 * ((2 * T) ^ (l + 1) +
    bad.indicator (fun _ => ((n : ℝ) ^ 7) ^ (l + 1)) ω)
  have hMi : Integrable M (μ n) :=
    ((integrable_const _).add ((integrable_const _).indicator hbm)).const_mul _
  have hMI : ∫ ω, M ω ∂(μ n) = c (l + 1) * N1 * ((2 * T) ^ (l + 1) +
      (μ n).real bad * ((n : ℝ) ^ 7) ^ (l + 1)) := by
    simp only [M]
    rw [integral_const_mul, integral_add (integrable_const _) ((integrable_const _).indicator hbm),
      integral_const, integral_indicator_const _ hbm]
    simp
  have hmom : ∫ ω, |Z n ω s.1 s.2| ^ (l + 2) ∂(μ n) ≤ χ n ^ (l + 1) := by
    have h1 : ∫ ω, |Z n ω s.1 s.2| ^ (l + 2) ∂(μ n) ≤ ∫ _ω, χ n ^ (l + 1) ∂(μ n) := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun ω => by positivity)
        (integrable_const _) (Eventually.of_forall fun ω => ?_)
      calc |Z n ω s.1 s.2| ^ (l + 2) ≤ χ n ^ (l + 2) :=
            pow_le_pow_left₀ (abs_nonneg _) ((E.law n s.1 s.2).bdd ω) _
        _ ≤ _ := pow_le_pow_of_le_one hχ (E.le_one n) (Nat.le_succ _)
    simpa using h1
  have key := site_expansion (P := μ n) (R := R) (ξ := fun ω => Z n ω s.1 s.2) (χ := χ n) (l := l)
    (kp := fun k => kpZ μ Z k n s)
    (c0 := PowerCounting.hkrConst l * ∫ ω, |Z n ω s.1 s.2| ^ (l + 2) ∂(μ n)) (g := g)
    (N := ∑ k ∈ range (l + 1), c k * ((n : ℝ) ^ 7) ^ k * N1) (M := M)
    (dropE_measurable (E.meas n) s) (E.meas n s.1 s.2) (dropE_indep (E.meas n) (E.indep n) s)
    (E.law n s.1 s.2).bdd (hX n s l) (fun r k => line_contDiff hH (matOf r) s.1 s.2 k)
    (fun k => line_measurable hH s k) (fun k hk ω t ht => ?_) hMi (fun ω t ht => ?_)
  · simp only [hg, replaceRealEntry_original] at key
    refine key.trans ?_
    rw [hMI]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmom
      (PowerCounting.hkrConst_nonneg l)) ?_
    have := hc (l + 1)
    have : 0 ≤ 2 * T := by linarith
    positivity
  · rw [hg]
    refine (hC v s ω t (ht.trans (E.le_one n)) k).trans ?_
    exact single_le_sum (f := fun k => c k * ((n : ℝ) ^ 7) ^ k * N1)
      (fun j _ => mul_nonneg (mul_nonneg (hc j) (by positivity)) hN)
      (mem_range.mpr (Nat.lt_succ_of_le hk))
  · rw [hg]
    have hc1 := hc (l + 1)
    have hT0 : 0 ≤ 2 * T := by linarith
    by_cases hω : ω ∈ bad
    · refine (hC v s ω t (ht.trans (E.le_one n)) (l + 1)).trans ?_
      simp only [M, Set.indicator_of_mem hω]
      have : 0 ≤ c (l + 1) * N1 * (2 * T) ^ (l + 1) := by positivity
      linarith
    · refine (hF v s ω T hT1 hT (not_lt.mp hω) t ht (l + 1)).trans ?_
      simp only [M, Set.indicator_of_notMem hω]
      exact le_of_eq (by ring)

/-- **The remainder**: for `D > 0` and each fixed order `ℓ > 4 (N0 + D + 4) / cχ + 1`, where `N0` is
the growth exponent and `cχ` the support exponent, `∑_{μ,i} |ℛ| ≤ n^{-D}` eventually, uniformly
in `v`. -/
theorem LineEnv.remainder_of_lt (H : LineEnv μ p B A Z zz w χ C4 cχ) (hX : CumExp μ p Z χ)
    (hG : FamGrowth B A zz G c N0) (hc : ∀ k, 0 ≤ c k)
    (hS : ∀ n v s, ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞)) (G n v s)) {D : ℝ} (hD : 0 < D)
    {l : ℕ} (hl : 4 * ((N0 : ℝ) + D + 4) / cχ + 1 < l) :
    ∀ᶠ n : ℕ in atTop, ∀ v : V n, ∑ s : Sx p n,
      ‖(∫ ω, (Z n ω s.1 s.2 : ℂ) * G n v s (Z n ω) ∂(μ n)) - ∑ k ∈ Icc 1 l,
        ((kpZ μ Z k n s / k.factorial : ℝ) : ℂ) * ∫ ω, iteratedDeriv k
          (fun r => G n v s (replaceRealEntry (Z n ω) s.1 s.2 r)) (Z n ω s.1 s.2) ∂(μ n)‖ ≤
      (n : ℝ) ^ (-D) := by
  have hcχ := H.ent.c_pos
  set F0 : ℝ := N0 + D + 4 with hF0
  have hF0p : 0 < F0 := by positivity
  have hlF : F0 ≤ cχ / 4 * ((l + 1 : ℕ) : ℝ) := by
    have h1 : 4 * F0 / cχ < ((l + 1 : ℕ) : ℝ) := by push_cast; linarith
    rw [div_lt_iff₀ hcχ] at h1
    linarith
  set c1 := PowerCounting.hkrConst l * c (l + 1) * 2 with hc1
  have hhk := PowerCounting.hkrConst_nonneg l
  have hcl := hc (l + 1)
  filter_upwards [H.site_remainder hX hG hc hS l, H.small, H.card,
    H.beta (cχ / 2) (by linarith) (7 * ((l + 1 : ℕ) : ℝ) + F0) (by positivity),
    eventually_le_rpow 8 (half_pos hcχ), eventually_le_rpow 2 (by linarith : 0 < cχ / 4),
    eventually_ge_atTop (Nat.ceil c1), eventually_one_le_natCast]
    with n h1 h2 h3 h4 h5 h6 h7 hn v
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le one_pos hn
  have hχ0 : 0 < χ n := (Real.rpow_pos_of_pos hn0 _).trans_le (H.ent.low n)
  have hw := H.one_le_w n v
  set T : ℝ := (n : ℝ) ^ (-(cχ / 2)) / χ n with hTd
  have hTχ : χ n * T = (n : ℝ) ^ (-(cχ / 2)) := by rw [hTd]; field_simp
  have hinv : (n : ℝ) ^ (cχ / 2) * (n : ℝ) ^ (-(cχ / 2)) = 1 := by
    rw [← Real.rpow_add hn0, add_neg_cancel, Real.rpow_zero]
  have hT1 : (n : ℝ) ^ (cχ / 2) * w n v ≤ T := by
    rw [hTd, le_div_iff₀ hχ0, mul_assoc]
    calc _ ≤ (n : ℝ) ^ (cχ / 2) * (n : ℝ) ^ (-cχ) :=
          mul_le_mul_of_nonneg_left (h2 v) (Real.rpow_pos_of_pos hn0 _).le
      _ = _ := by rw [← Real.rpow_add hn0]; congr 1; ring
  have hT2 : 1 ≤ 2 * T := by
    have h8 : 1 ≤ (n : ℝ) ^ (cχ / 2) := Real.one_le_rpow hn (by linarith)
    have : 1 ≤ (n : ℝ) ^ (cχ / 2) * w n v := by nlinarith
    linarith
  have hT3 : 8 * χ n * T ≤ 1 := by
    rw [mul_assoc, hTχ, ← hinv]
    exact mul_le_mul_of_nonneg_right h5 (Real.rpow_pos_of_pos hn0 _).le
  have hc1n : c1 ≤ n := (Nat.le_ceil c1).trans (by exact_mod_cast h7)
  have hNe : (n : ℝ) ^ N0 = (n : ℝ) ^ (N0 : ℝ) := (Real.rpow_natCast _ _).symm
  have hs : ∀ s : Sx p n,
      ‖(∫ ω, (Z n ω s.1 s.2 : ℂ) * G n v s (Z n ω) ∂(μ n)) - ∑ k ∈ Icc 1 l,
        ((kpZ μ Z k n s / k.factorial : ℝ) : ℂ) * ∫ ω, iteratedDeriv k
          (fun r => G n v s (replaceRealEntry (Z n ω) s.1 s.2 r)) (Z n ω s.1 s.2) ∂(μ n)‖ ≤
      (n : ℝ) ^ (-(D + 3)) := by
    intro s
    refine (h1 v s T hT2 hT3).trans ?_
    have q1 : χ n ^ (l + 1) * (2 * T) ^ (l + 1) ≤ (n : ℝ) ^ (-F0) := by
      rw [← mul_pow]
      have e1 : χ n * (2 * T) ≤ (n : ℝ) ^ (-(cχ / 4)) := by
        calc _ = 2 * (n : ℝ) ^ (-(cχ / 2)) := by rw [← hTχ]; ring
          _ ≤ (n : ℝ) ^ (cχ / 4) * (n : ℝ) ^ (-(cχ / 2)) :=
              mul_le_mul_of_nonneg_right h6 (Real.rpow_pos_of_pos hn0 _).le
          _ = _ := by rw [← Real.rpow_add hn0]; congr 1; ring
      calc _ ≤ ((n : ℝ) ^ (-(cχ / 4))) ^ (l + 1) :=
            pow_le_pow_left₀ (mul_nonneg hχ0.le (by linarith)) e1 _
        _ = (n : ℝ) ^ (-(cχ / 4) * ((l + 1 : ℕ) : ℝ)) := by
            rw [Real.rpow_mul hn0.le, Real.rpow_natCast]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn (by linarith)
    have hp : (μ n).real {ω | T < beta2 (Jmat (B n) (A n) (zz n v) (Z n ω)) s.1 s.2} ≤
        (n : ℝ) ^ (-(7 * ((l + 1 : ℕ) : ℝ) + F0)) :=
      (measureReal_mono (fun ω hω => lt_of_le_of_lt hT1 hω) (measure_ne_top _ _)).trans (h4 (v, s))
    have q2 : χ n ^ (l + 1) * ((μ n).real
        {ω | T < beta2 (Jmat (B n) (A n) (zz n v) (Z n ω)) s.1 s.2} *
          ((n : ℝ) ^ 7) ^ (l + 1)) ≤ (n : ℝ) ^ (-F0) := by
      calc _ ≤ 1 * ((n : ℝ) ^ (-(7 * ((l + 1 : ℕ) : ℝ) + F0)) * ((n : ℝ) ^ 7) ^ (l + 1)) :=
            mul_le_mul (pow_le_one₀ hχ0.le (H.ent.le_one n))
              (mul_le_mul_of_nonneg_right hp (by positivity)) (by positivity) zero_le_one
        _ = _ := by
            have e2 : ((n : ℝ) ^ 7) ^ (l + 1) = (n : ℝ) ^ (7 * ((l + 1 : ℕ) : ℝ)) := by
              rw [← pow_mul, ← Real.rpow_natCast]; congr 1; push_cast; ring
            rw [one_mul, e2, ← Real.rpow_add hn0]; congr 1; ring
    rw [hNe]
    calc _ = PowerCounting.hkrConst l * c (l + 1) * (n : ℝ) ^ (N0 : ℝ) *
          (χ n ^ (l + 1) * (2 * T) ^ (l + 1) + χ n ^ (l + 1) * ((μ n).real
            {ω | T < beta2 (Jmat (B n) (A n) (zz n v) (Z n ω)) s.1 s.2} *
              ((n : ℝ) ^ 7) ^ (l + 1))) := by ring
      _ ≤ PowerCounting.hkrConst l * c (l + 1) * (n : ℝ) ^ (N0 : ℝ) *
          ((n : ℝ) ^ (-F0) + (n : ℝ) ^ (-F0)) :=
          mul_le_mul_of_nonneg_left (add_le_add q1 q2) (by positivity)
      _ = c1 * ((n : ℝ) ^ (N0 : ℝ) * (n : ℝ) ^ (-F0)) := by rw [hc1]; ring
      _ ≤ n * ((n : ℝ) ^ (N0 : ℝ) * (n : ℝ) ^ (-F0)) :=
          mul_le_mul_of_nonneg_right hc1n (by positivity)
      _ = _ := by
          nth_rewrite 1 [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_add hn0, ← Real.rpow_add hn0]; congr 1; rw [hF0]; ring
  refine (sum_le_sum fun s _ => hs s).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  calc _ ≤ (n : ℝ) ^ (3 : ℝ) * (n : ℝ) ^ (-(D + 3)) :=
        mul_le_mul_of_nonneg_right h3 (Real.rpow_pos_of_pos hn0 _).le
    _ = _ := by rw [← Real.rpow_add hn0]; congr 1; ring

/-- For every `D > 0` there is an order `ℓ` with `∑_{μ,i} |ℛ| ≤ n^{-D}` eventually. -/
theorem LineEnv.remainder (H : LineEnv μ p B A Z zz w χ C4 cχ) (hX : CumExp μ p Z χ)
    (hG : FamGrowth B A zz G c N0) (hc : ∀ k, 0 ≤ c k)
    (hS : ∀ n v s, ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞)) (G n v s)) {D : ℝ} (hD : 0 < D) :
    ∃ l : ℕ, 1 ≤ l ∧ ∀ᶠ n : ℕ in atTop, ∀ v : V n, ∑ s : Sx p n,
      ‖(∫ ω, (Z n ω s.1 s.2 : ℂ) * G n v s (Z n ω) ∂(μ n)) - ∑ k ∈ Icc 1 l,
        ((kpZ μ Z k n s / k.factorial : ℝ) : ℂ) * ∫ ω, iteratedDeriv k
          (fun r => G n v s (replaceRealEntry (Z n ω) s.1 s.2 r)) (Z n ω s.1 s.2) ∂(μ n)‖ ≤
      (n : ℝ) ^ (-D) := by
  have hcχ := H.ent.c_pos
  obtain ⟨l, hl⟩ := exists_nat_gt (4 * ((N0 : ℝ) + D + 4) / cχ + 1)
  have hl1 : (1 : ℝ) < l := by
    have : 0 < 4 * ((N0 : ℝ) + D + 4) / cχ := by positivity
    linarith
  exact ⟨l, by exact_mod_cast hl1.le, H.remainder_of_lt hX hG hc hS hD hl⟩

end Gen

/-! ### Products with `Y^{e-1} conj(Y)^e`, for any constants -/

section WpowGen

/-- The constants of `a Y^{e-1} conj(Y)^e`. -/
def cWp (c d : ℕ → ℝ) (e : ℕ) : ℕ → ℝ := cmul c (cmul (cpow d (e - 1)) (cpow d e))

theorem cWp_nonneg {c d : ℕ → ℝ} (hc : ∀ k, 0 ≤ c k) (hd : ∀ k, 0 ≤ d k) (e k : ℕ) :
    0 ≤ cWp c d e k :=
  cmul_nonneg hc (cmul_nonneg (cpow_nonneg hd _) (cpow_nonneg hd _)) k

theorem Growth.Wpow' {f g : ℝ → ℂ} {t b N N' : ℝ} {c d : ℕ → ℝ} (hf : Growth f t b N c)
    (hg : Growth g t b N' d) (hb : 1 ≤ b) {e : ℕ} (he : 1 ≤ e) :
    Growth (fun r => f r * AnisotropicLocalLaws.Wpow e (g r)) t b (N * N' ^ (2 * e - 1)) (cWp c d e) := by
  have hc : Growth (fun r => starRingEnd ℂ (g r)) t b N' d := by
    have h := hg.clm (Complex.conjCLE : ℂ →L[ℝ] ℂ) (R := 1)
      (fun v => by rw [one_mul]; exact (RCLike.norm_conj v).le) zero_le_one
    rwa [one_mul] at h
  have h := hf.mul ((hg.pow hb (e - 1)).mul (hc.pow hb e))
  have e1 : N' ^ (e - 1) * N' ^ e = N' ^ (2 * e - 1) := by rw [← pow_add]; congr 1; omega
  rw [e1] at h
  exact h

end WpowGen

end AnisotropicLocalLaws
