import AnisotropicLocalLaws.Fluctuation.AveragedCounting

/-! # Averaged estimates for the fluctuation `Υ°`

`PhiT` and `psiT` define the anisotropic scale and its square.
`QAss.higherT` bounds every higher-cumulant allocation for the averaged fluctuation.
`QAss.averaged_bound` gives the normalized tested trace scale `PhiT²`,
uniformly over spectral labels and deterministic test matrices in the unit ball.
-/

open MeasureTheory Filter Finset ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section Stoch
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {U : ℕ → Type*} {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {z : ∀ n, U n → ℂ} {PiD : ∀ n, U n → Matrix (Ix p n) (Ix p n) ℂ}
  {im_m φ : ∀ n, U n → ℝ} {K : ℝ} {χ : ℕ → ℝ} {C4 cχ KL : ℝ}

/-- `Φ_φ = (1+φ)³ (χ + ϱ_φ)`. -/
noncomputable def PhiT (z : ∀ n, U n → ℂ) (im_m φ : ∀ n, U n → ℝ) (χ : ℕ → ℝ) (n : ℕ) (u : U n) : ℝ :=
  (1 + φ n u) ^ 3 * (χ n + rr z im_m φ n u)

/-- `ψ = Φ²`. -/
noncomputable def psiT (z : ∀ n, U n → ℂ) (im_m φ : ∀ n, U n → ℝ) (χ : ℕ → ℝ) (n : ℕ)
    (w : Wx U p n) : ℝ :=
  PhiT z im_m φ χ n w.1 ^ 2

theorem rr_sq (S : Standing μ p B A Z z PiD im_m φ K) (n : ℕ) (u : U n) :
    rr z im_m φ n u ^ 2 = rho2 z im_m φ n u :=
  Real.sq_sqrt (S.rho2_nonneg n u)

/-- The parameters of the power counting, for large `n`. -/
theorem QAss.avP (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) :
    ∀ᶠ n : ℕ in atTop, ∀ u : U n, AvP (n : ℝ) ((n : ℝ) ^ (-(1 / 2) : ℝ)) (χ n) (rr z im_m φ n u)
      (1 + φ n u) K := by
  filter_upwards [H.rho_le, H.small, eventually_one_le_natCast] with n h1 h2 hn u
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le one_pos hn
  have S := H.std
  exact
    { h_pos := Real.rpow_pos_of_pos hn0 _
      N_eq := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
        norm_num
        rw [Real.rpow_neg_one, inv_inv]
      h_le := H.ent.low n
      x_le := H.ent.le_one n
      r_nonneg := Real.sqrt_nonneg _
      r_le := Real.sqrt_le_one.mpr (h1 u)
      a_ge := by linarith [S.phi_nonneg n u]
      ax := (h2 u).trans (Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith [H.ent.c_pos]))
      ninv := ninv_le_rho S n u
      K_ge := S.one_le }

/-! ### Deterministic bounds -/

/-- All polynomial bounds, with one exponent. -/
theorem QAss.polyT [∀ n, IsProbabilityMeasure (μ n)] (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL)
    (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    (∀ᶠ n : ℕ in atTop, (Fintype.card (Sx p n) : ℝ) ≤ (n : ℝ) ^ C) ∧
    (∀ᶠ n : ℕ in atTop, ∀ (w : Wx U p n) (s : Sx p n) ω, ∀ r ≤ k,
      ‖iteratedDeriv r (aT B A z Z n w s ω) (Z n ω s.1 s.2)‖ ≤ (n : ℝ) ^ C) ∧
    (∀ᶠ n : ℕ in atTop, ∀ (w : Wx U p n) (s : Sx p n) ω, ∀ r ≤ k,
      ‖iteratedDeriv r (yT B A z Z n w s ω) (Z n ω s.1 s.2)‖ ≤ (n : ℝ) ^ C) ∧
    (∀ᶠ n : ℕ in atTop, ∀ (w : Wx U p n) ω, ‖Tv B A z Z n w ω‖ ≤ (n : ℝ) ^ C) ∧
    ∀ᶠ n : ℕ in atTop, ∀ w : Wx U p n, (n : ℝ) ^ (-C) ≤ psiT z im_m φ χ n w := by
  have L := H.lineEnvW
  obtain ⟨gA, gY, -⟩ := H.growth_T
  set m : ℕ := 7 * k + 29 with hm
  set c := ∑ r ∈ range (k + 1), (cJ r + cT r) with hc
  have hsc : ∀ r ≤ k, cJ r ≤ c ∧ cT r ≤ c := fun r hr => by
    have h := single_le_sum (f := fun r => cJ r + cT r)
      (fun r _ => add_nonneg (cJ_nonneg r) (cT_nonneg r)) (mem_range.mpr (Nat.lt_succ_of_le hr))
    have h1 := cJ_nonneg r
    have h2 := cT_nonneg r
    change cJ r + cT r ≤ c at h
    exact ⟨by linarith, by linarith⟩
  have hbig : ∀ᶠ n : ℕ in atTop, c ≤ n := by
    filter_upwards [eventually_ge_atTop (Nat.ceil c)] with n hn
    exact (Nat.le_ceil c).trans (by exact_mod_cast hn)
  have key : ∀ (n : ℕ) (y : ℝ) (r j : ℕ), (1 : ℝ) ≤ n → r ≤ k → j ≤ 28 → 0 ≤ y → y ≤ n →
      y * ((n : ℝ) ^ 7) ^ r * (n : ℝ) ^ j ≤ (n : ℝ) ^ (m : ℝ) := by
    intro n y r j hn hr hj hy hyn
    rw [Real.rpow_natCast, ← pow_mul]
    calc _ ≤ (n : ℝ) * (n : ℝ) ^ (7 * k) * (n : ℝ) ^ 28 := by
          have := pow_le_pow_right₀ hn (Nat.mul_le_mul_left 7 hr)
          have := pow_le_pow_right₀ hn hj
          gcongr
      _ = _ := by rw [hm]; ring
  refine ⟨(m : ℝ), Nat.cast_nonneg _, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [card_sites H.std, eventually_one_le_natCast] with n h hn
    exact h.trans (Real.rpow_le_rpow_of_exponent_le hn (by rw [hm]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]))
  · filter_upwards [L.crude gA, hbig, eventually_one_le_natCast] with n h h2 hn w s ω r hr
    exact (h w s ω _ (H.ent.abs_le_one n ω s.1 s.2) r).trans
      (key n _ r 14 hn hr (by norm_num) (cJ_nonneg r) ((hsc r hr).1.trans h2))
  · filter_upwards [L.crude gY, hbig, eventually_one_le_natCast] with n h h2 hn w s ω r hr
    exact (h w s ω _ (H.ent.abs_le_one n ω s.1 s.2) r).trans
      (key n _ r 28 hn hr le_rfl (cT_nonneg r) ((hsc r hr).2.trans h2))
  · filter_upwards [L.crude gY, hbig, eventually_one_le_natCast] with n h h2 hn w ω
    rcases isEmpty_or_nonempty (Sx p n) with hS | ⟨⟨s⟩⟩
    · have h1 := T_decomp (B := B) (A := A) (z := z) (Z := Z) n w ω
      have h2 := T_cancel (B := B) (A := A) (z := z) (Z := Z) H.std n w ω
      rw [univ_eq_empty, sum_empty] at h1 h2
      rw [h1, zero_add, ← neg_neg (GT B A z Z n w ω), ← h2, neg_zero, norm_zero]
      positivity
    · have h1 := h w s ω _ (H.ent.abs_le_one n ω s.1 s.2) 0
      rw [iteratedDeriv_zero] at h1
      change ‖HYT B A z n w (replaceRealEntry (Z n ω) s.1 s.2 (Z n ω s.1 s.2))‖ ≤ _ at h1
      rw [replaceRealEntry_original] at h1
      refine h1.trans ((key n _ 0 28 hn (Nat.zero_le _) le_rfl (cT_nonneg 0)
        ((hsc 0 (Nat.zero_le _)).2.trans h2)).trans_eq' ?_)
      simp
  · filter_upwards [H.avP, eventually_one_le_natCast] with n hP hn w
    have P := hP w.1
    have hn0 : (0 : ℝ) < n := lt_of_lt_of_le one_pos hn
    have hh := P.h_pos
    have hx := P.x_nonneg
    have hr := P.r_nonneg
    have hΦ : (n : ℝ) ^ (-(1 / 2) : ℝ) ≤ PhiT z im_m φ χ n w.1 := by
      unfold PhiT
      calc (n : ℝ) ^ (-(1 / 2) : ℝ) ≤ 1 * (χ n + rr z im_m φ n w.1) := by
            rw [one_mul]; linarith [P.h_le]
        _ ≤ _ := mul_le_mul_of_nonneg_right (one_le_pow₀ P.a_ge) (by positivity)
    have e : (n : ℝ) ^ (-(1 : ℝ)) = ((n : ℝ) ^ (-(1 / 2) : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
    calc (n : ℝ) ^ (-(m : ℝ)) ≤ (n : ℝ) ^ (-(1 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hn (by rw [hm]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k])
      _ = _ := e
      _ ≤ psiT z im_m φ χ n w := pow_le_pow_left₀ hh.le hΦ 2

/-- `𝒯` is bounded for each fixed `n`. -/
theorem T_bounded (S : Standing μ p B A Z z PiD im_m φ K) (E : Entries μ p Z χ C4 cχ) (n : ℕ)
    (w : Wx U p n) : ∃ C : ℝ, ∀ ω, ‖Tv B A z Z n w ω‖ ≤ C := by
  have hc : Continuous fun r : Sx p n → ℝ => HYT B A z n w (matOf r) :=
    (HYT_contDiff S n w).continuous.comp matOf_continuous
  have hK : IsCompact (Set.pi Set.univ fun _ : Sx p n => Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  exact ⟨C, fun ω => hC (fun s => Z n ω s.1 s.2) fun s _ => abs_le.mp (E.abs_le_one n ω s.1 s.2)⟩

variable [∀ n, IsProbabilityMeasure (μ n)]

/-- The averaged coefficient and fluctuation derivatives satisfy
the site bounds with the displayed comparison scales. -/
theorem QAss.siteBoundsT (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) :
    SiteBounds μ (dAT B A Z z) (dYT B A Z z) (fun n (w : Wx U p n) => φ n w.1)
      (fun n w => 2 * K * (1 + φ n w.1) * n)
      (fun n w => (2 * K + 2) * (1 + φ n w.1) * rho2 z im_m φ n w.1)
      (fun n w => (n : ℝ)⁻¹ ^ 2 * 2 * (2 * ((K + 2) * n) * nrho z im_m φ n w.1) +
        (n : ℝ)⁻¹ * ((XiQ z im_m φ χ n w.1 + XiQ z im_m φ χ n w.1) *
          (cMix K * (n : ℝ) ^ 2 * rr z im_m φ n w.1)))
      (fun n w => (n : ℝ)⁻¹ * (2 * (1 + φ n w.1) ^ (1 + 1)) *
        ((n : ℝ)⁻¹ * (cMix K * (n : ℝ) ^ 2 * rr z im_m φ n w.1) +
          K * (n : ℝ) ^ 2 * (XiQ z im_m φ χ n w.1 + XiQ z im_m φ χ n w.1)))
      (fun n w => (1 + φ n w.1) ^ (2 - 1) * ((2 * K + 2) * (1 + φ n w.1) * rho2 z im_m φ n w.1) *
        ((n : ℝ)⁻¹ * (cMix K * (n : ℝ) ^ 2 * rr z im_m φ n w.1))) where
  φ_nonneg n w := H.std.phi_nonneg n w.1
  α_nonneg n w := by have := H.std.one_le; have := H.std.phi_nonneg n w.1; positivity
  β_nonneg n w := by
    have := H.std.one_le; have := H.std.phi_nonneg n w.1; have := H.std.rho2_nonneg n w.1
    positivity
  sumA r := sumA_T H.std r
  supY l hl := dY_unif H l hl
  g0 := g0_T H
  g1 := g1_T H
  g2 := g2_T H

theorem cMix_nonneg (K : ℝ) : 0 ≤ cMix K := by unfold cMix; positivity

theorem act_card_le {e k : ℕ} (he : 1 ≤ e) {κ : Fin (2 * e) → ℕ}
    (hκ : κ ∈ piAntidiag (univ : Finset (Fin (2 * e))) k) : (act κ).card ≤ k := by
  have hs := sum_act he hκ
  have h : (act κ).card ≤ ∑ i ∈ act κ, κ i := by
    rw [card_eq_sum_ones]
    exact sum_le_sum fun i hi => one_le_of_act hi
  omega

/-- **The higher cumulants**: `𝒲 ≺ ψ^{w+1}` for every pattern, `k ≥ 2`. -/
theorem QAss.higherT (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) (e k : ℕ) (he : 1 ≤ e)
    (hk : 2 ≤ k) (κ : Fin (2 * e) → ℕ) (hκ : κ ∈ piAntidiag (univ : Finset (Fin (2 * e))) k) :
    SDom μ (famW he (fun n (_ : Wx U p n) => cZ χ k n) (dAT B A Z z) (dYT B A Z z) κ)
      (fun n w _ => psiT z im_m φ χ n w ^ ((act κ).card + 1)) := by
  have S := H.std
  have hK := S.one_le
  have hCb : (0 : ℝ) ≤ 2 * K + 2 := by linarith
  have hcm := cMix_nonneg K
  obtain ⟨C, hC0, h1, -, -, h4, -⟩ := H.polyT k
  have SD : SiteData μ (fun n (_ : Wx U p n) => cZ χ k n) (dAT B A Z z) (dYT B A Z z)
      (fun n w ω => ‖Tv B A z Z n w ω‖) C :=
    { C_nonneg := hC0
      c_nonneg := fun n _ => H.ent.cZ_nonneg k n
      c_le := fun n _ => H.ent.cZ_le k n
      card := h1
      dA_nonneg := fun _ _ _ _ _ => norm_nonneg _
      dY_nonneg := fun _ _ _ _ _ => norm_nonneg _
      dA_meas := fun n w s r => (meas_line H.ent s (HAT_contDiff S n w s) r).norm
      dY_meas := fun n w s l => (meas_line H.ent s (HYT_contDiff S n w) l).norm
      Y_meas := fun n w => (measurable_of_matrix (H.ent.meas n)
        (HYT_contDiff S n w).continuous).aestronglyMeasurable.norm
      Y_nonneg := fun _ _ _ => norm_nonneg _
      dY_zero := fun n w s ω => by rw [dYT, iteratedDeriv_zero, T_at_entry]
      Y_le := h4 }
  have SB := H.siteBoundsT
  -- the deterministic forms
  have conv : ∀ n (w : Wx U p n), (0 : ℝ) < n →
      rho2 z im_m φ n w.1 = rr z im_m φ n w.1 ^ 2 ∧
        nrho z im_m φ n w.1 = n * rr z im_m φ n w.1 ^ 2 ∧
        XiQ z im_m φ χ n w.1 = (1 + φ n w.1) ^ 4 * (χ n + rr z im_m φ n w.1) ^ 3 := fun n w hn =>
    ⟨(rr_sq S n w.1).symm, nrho_eq S hn w.1, rfl⟩
  rcases Nat.lt_or_ge k 3 with hk3 | hk3
  · obtain rfl : k = 2 := by omega
    rcases Nat.eq_zero_or_pos (act κ).card with h0 | hpos
    · -- `w = 0`: the parity bound
      have hact : act κ = ∅ := Finset.card_eq_zero.mp h0
      have hr : ordA he κ = 2 := by
        have := sum_act he hκ
        rw [hact, sum_empty] at this
        omega
      have hb := famW_dom_of_keep SD he κ ∅ ∅ (disjoint_empty_left _) (by rw [union_empty, hact])
        (b := fun _ _ _ => 1) (fun _ _ _ => zero_le_one)
        (G := fun n w => (n : ℝ)⁻¹ * ((16 * ((1 + φ n w.1) + (1 + φ n w.1)) ^ 2) *
          (cMix K * (n : ℝ) ^ 2 * rr z im_m φ n w.1 + cMix K * (n : ℝ) ^ 2 * rr z im_m φ n w.1)))
        (fun i hi => absurd hi (Finset.notMem_empty i))
        ((parity_T S).mono_left fun n w ω => le_of_eq (by rw [hr]; simp only [prod_empty, mul_one]))
      refine SDom.of_const_mul (128 * cMix K) (fun n w _ => pow_nonneg (by unfold psiT; positivity) _) (hb.mono_right_ev ?_)
      filter_upwards [H.avP] with n hP w ω
      have := (hP w.1).c20 hcm
      rw [h0]
      simp only [prod_empty]
      unfold cZ psiT PhiT
      exact this
    · rcases higher_cumulants_ii_cases SD SB he le_rfl hκ (by omega) with
        ⟨-, hc, h⟩ | ⟨-, hc, h⟩ | ⟨-, hc, h⟩
      · rw [hc]
        refine SDom.of_const_mul (8 * (K + 2) * (2 * K + 2) + 4 * cMix K * (2 * K + 2))
          (fun n w _ => pow_nonneg (by unfold psiT; positivity) _) (h.mono_right_ev ?_)
        filter_upwards [H.avP, eventually_natCast_pos] with n hP hn w ω
        obtain ⟨e1, e2, e3⟩ := conv n w hn
        have := (hP w.1).c02 hCb hcm
        unfold cZ psiT PhiT
        rw [e1, e2, e3]
        exact this
      · have hc' : (act κ).card = 1 := by omega
        rw [hc']
        refine SDom.of_const_mul (2 * cMix K + 4 * K) (fun n w _ => pow_nonneg (by unfold psiT; positivity) _) (h.mono_right_ev ?_)
        filter_upwards [H.avP, eventually_natCast_pos] with n hP hn w ω
        obtain ⟨e1, e2, e3⟩ := conv n w hn
        have := (hP w.1).c11 hcm
        unfold cZ psiT PhiT
        rw [e3, show (2 : ℕ) - 2 = 0 from rfl, pow_zero]
        exact this
      · have hc' : (act κ).card = 1 := by omega
        rw [hc']
        refine SDom.of_const_mul ((2 * K + 2) * cMix K) (fun n w _ => pow_nonneg (by unfold psiT; positivity) _)
          (h.mono_right_ev ?_)
        filter_upwards [H.avP, eventually_natCast_pos] with n hP hn w ω
        obtain ⟨e1, e2, e3⟩ := conv n w hn
        have := (hP w.1).c01 hCb hcm
        unfold cZ psiT PhiT
        rw [e1, show (2 : ℕ) - 2 = 0 from rfl, pow_zero]
        exact this
  · have h := higher_cumulants_ii SD SB he hκ
    refine SDom.of_const_mul ((2 * K + 2) ^ (act κ).card * (2 * K)) (fun n w _ => pow_nonneg (by unfold psiT; positivity) _)
      (h.mono_right_ev ?_)
    filter_upwards [H.avP, eventually_natCast_pos] with n hP hn w ω
    obtain ⟨e1, e2, e3⟩ := conv n w hn
    have := (hP w.1).gen hk3 (act_card_le he hκ) hCb
    unfold cZ psiT PhiT
    rw [e1]
    exact this

/-- The normalized tested trace of `Υ°` is stochastically
dominated by `PhiT²`, uniformly over spectral labels and test matrices
of operator norm at most one. -/
theorem QAss.averaged_bound (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) :
    SDom μ (fun n (w : Wx U p n) ω => ‖Tv B A z Z n w ω‖)
      (fun n w _ => PhiT z im_m φ χ n w.1 ^ 2) := by
  have S := H.std
  have E := H.ent
  have hX := E.cumExp
  have L := H.lineEnvW
  have hK := S.one_le
  have hcm := cMix_nonneg K
  obtain ⟨-, -, gE⟩ := H.growth_T
  have mY0 : ∀ n (w : Wx U p n), AEStronglyMeasurable (Tv B A z Z n w) (μ n) := fun n w =>
    (measurable_of_matrix (E.meas n) (HYT_contDiff S n w).continuous).aestronglyMeasurable
  have D : StepData μ (aT B A z Z) (yT B A z Z) (fun n s ω => Z n ω s.1 s.2) (Tv B A z Z)
      (GT B A z Z) (kpZ μ Z) (cZ χ) (psiT z im_m φ χ) :=
    { decomp := fun n w ω => T_decomp n w ω
      cancel := fun n w ω => T_cancel S n w ω
      at_entry := fun n w s ω => T_at_entry n w s ω
      smooth_a := fun k n w s ω => line_contDiff (HAT_contDiff S n w s) (Z n ω) s.1 s.2 k
      smooth_Y := fun k n w s ω => line_contDiff (HYT_contDiff S n w) (Z n ω) s.1 s.2 k
      meas_ξ := fun n s => (E.meas n s.1 s.2).aestronglyMeasurable
      meas_a := fun k n w s => meas_line E s (HAT_contDiff S n w s) k
      meas_Y := fun k n w s => meas_line E s (HYT_contDiff S n w) k
      meas_Y₀ := mY0
      bdd_ξ := Eventually.of_forall fun n s ω => E.abs_le_one n ω s.1 s.2
      bdd := fun k => H.polyT k
      all_moments := fun k _ n w => by
        obtain ⟨C, hC⟩ := T_bounded S E n w
        refine Integrable.of_bound ((mY0 n w).norm.pow _) (C ^ (2 * k))
          (Eventually.of_forall fun ω => ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hC ω) _
      ψ_nonneg := fun n w => sq_nonneg _
      c_nonneg := E.cZ_nonneg
      c_le := E.cZ_le
      kp_one := E.kp_one
      kp_le := fun k hk => ⟨_, Ccum_nonneg E.C4_nonneg (k + 1), E.kp_le k hk⟩
      second := by
        refine SDom.of_const_mul (4 * (K + 2) * K + 2 * cMix K) (fun n w _ => pow_nonneg (by unfold psiT; positivity) _)
          (((g0_T H).det_mul (fun n _ => (n : ℝ)⁻¹) fun n _ =>
            inv_nonneg.mpr (Nat.cast_nonneg n)).mono_right_ev ?_)
        filter_upwards [H.avP, eventually_natCast_pos] with n hP hn w ω
        have e2 : nrho z im_m φ n w.1 = n * rr z im_m φ n w.1 ^ 2 := nrho_eq S hn w.1
        have e3 : XiQ z im_m φ χ n w.1 = (1 + φ n w.1) ^ 4 * (χ n + rr z im_m φ n w.1) ^ 3 := rfl
        have := (hP w.1).second hcm
        unfold psiT PhiT
        rw [e2, e3]
        exact this
      higher := fun e k he hk κ hκ => H.higherT e k he hk κ hκ
      remainder := fun e he D hD => by
        obtain ⟨l, hl1, hr⟩ := L.remainder hX (gE e he) (cWp_nonneg cJ_nonneg cT_nonneg e)
          (fun n w s => HET_contDiff S e n w s) hD
        refine ⟨l, hl1, ?_⟩
        filter_upwards [hr] with n h w
        refine (le_of_eq (sum_congr rfl fun s _ => ?_)).trans (h w)
        simp only [aT, yT, HET, replaceRealEntry_original] }
  exact D.dom

end Stoch

end AnisotropicLocalLaws
