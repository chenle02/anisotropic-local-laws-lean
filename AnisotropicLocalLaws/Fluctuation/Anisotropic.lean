import AnisotropicLocalLaws.Fluctuation.AnisotropicFirstTerm

/-! # Anisotropic fluctuation estimates

`QAss.second_U` bounds the signed first-order derivative sum.
`QAss.higherU` bounds every higher-cumulant derivative allocation.
`QAss.aniso_bound` gives the bilinear form of `Υ°` scale `(1 + φ)³ (χ + ϱ)`.
`Model.aniso_Ups` gives the full fluctuation estimate under the stated eventual scale bounds.
-/

open MeasureTheory Filter Finset ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section Det
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]

/-- `Γ_o` in terms of the two projections. -/
theorem Gamo_eq_proj (M : Matrix (Idx p n) (Idx p n) ℂ) :
    Gamo M = ninv n • (P1 * Mᵀ * P2 + P2 * Mᵀ * P1) := by
  rw [Gamo]
  congr 1
  ext (a | a | a) (b | b | b) <;>
    simp [transposeChannels, P1, P2, Matrix.mul_apply, Matrix.fromBlocks, Matrix.one_apply,
      Fintype.sum_sum_type]

end Det

section Stoch
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {U : ℕ → Type*} {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {z : ∀ n, U n → ℂ} {PiD : ∀ n, U n → Matrix (Ix p n) (Ix p n) ℂ}
  {im_m φ : ∀ n, U n → ℝ} {K : ℝ} {χ : ℕ → ℝ} {C4 cχ KL : ℝ}

/-- `Υ_{xy}`. -/
noncomputable def UpsU (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (A : ∀ n, Matrix (Fin n) (Fin n) ℝ) (z : ∀ n, U n → ℂ)
    (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ) (n : ℕ) (v : Ux U p n) (ω : Ω n) : ℂ :=
  v.2.1.1 ⬝ᵥ (Ups (B n) (A n) (z n v.1) (Z n ω) *ᵥ v.2.2.1)

/-- `Υ°` is bounded for each fixed `n`. -/
theorem U_bounded (S : Standing μ p B A Z z PiD im_m φ K) (E : Entries μ p Z χ C4 cχ) (n : ℕ)
    (v : Ux U p n) : ∃ C : ℝ, ∀ ω, ‖Uv B A z Z n v ω‖ ≤ C := by
  have hc : Continuous fun r : Sx p n → ℝ => HYU B A z n v (matOf r) :=
    (HYU_contDiff S n v).continuous.comp matOf_continuous
  have hK : IsCompact (Set.pi Set.univ fun _ : Sx p n => Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  exact ⟨C, fun ω => hC (fun s => Z n ω s.1 s.2) fun s _ => abs_le.mp (E.abs_le_one n ω s.1 s.2)⟩

theorem QAss.PhiT_pos (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) (n : ℕ) (u : U n) :
    0 ≤ PhiT z im_m φ χ n u := by
  unfold PhiT
  have := H.std.phi_nonneg n u
  have := H.ent.χ_nonneg n
  have := Real.sqrt_nonneg (rho2 z im_m φ n u)
  unfold rr
  positivity

/-- All polynomial bounds, with one exponent. -/
theorem QAss.polyU [∀ n, IsProbabilityMeasure (μ n)] (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL)
    (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    (∀ᶠ n : ℕ in atTop, (Fintype.card (Sx p n) : ℝ) ≤ (n : ℝ) ^ C) ∧
    (∀ᶠ n : ℕ in atTop, ∀ (v : Ux U p n) (s : Sx p n) ω, ∀ r ≤ k,
      ‖iteratedDeriv r (aU B A z Z n v s ω) (Z n ω s.1 s.2)‖ ≤ (n : ℝ) ^ C) ∧
    (∀ᶠ n : ℕ in atTop, ∀ (v : Ux U p n) (s : Sx p n) ω, ∀ r ≤ k,
      ‖iteratedDeriv r (yU B A z Z n v s ω) (Z n ω s.1 s.2)‖ ≤ (n : ℝ) ^ C) ∧
    (∀ᶠ n : ℕ in atTop, ∀ (v : Ux U p n) ω, ‖Uv B A z Z n v ω‖ ≤ (n : ℝ) ^ C) ∧
    ∀ᶠ n : ℕ in atTop, ∀ v : Ux U p n, (n : ℝ) ^ (-C) ≤ PhiT z im_m φ χ n v.1 := by
  have L := H.lineEnvU
  obtain ⟨gA, gY, -⟩ := H.growth_U
  set m : ℕ := 7 * k + 27 with hm
  set c := ∑ r ∈ range (k + 1), (cJ r + cU r) with hc
  have hsc : ∀ r ≤ k, cJ r ≤ c ∧ cU r ≤ c := fun r hr => by
    have h := single_le_sum (f := fun r => cJ r + cU r)
      (fun r _ => add_nonneg (cJ_nonneg r) (cU_nonneg r)) (mem_range.mpr (Nat.lt_succ_of_le hr))
    have h1 := cJ_nonneg r
    have h2 := cU_nonneg r
    change cJ r + cU r ≤ c at h
    exact ⟨by linarith, by linarith⟩
  have hbig : ∀ᶠ n : ℕ in atTop, c ≤ n := by
    filter_upwards [eventually_ge_atTop (Nat.ceil c)] with n hn
    exact (Nat.le_ceil c).trans (by exact_mod_cast hn)
  have key : ∀ (n : ℕ) (y : ℝ) (r j : ℕ), (1 : ℝ) ≤ n → r ≤ k → j ≤ 26 → 0 ≤ y → y ≤ n →
      y * ((n : ℝ) ^ 7) ^ r * (n : ℝ) ^ j ≤ (n : ℝ) ^ (m : ℝ) := by
    intro n y r j hn hr hj hy hyn
    rw [Real.rpow_natCast, ← pow_mul]
    calc _ ≤ (n : ℝ) * (n : ℝ) ^ (7 * k) * (n : ℝ) ^ 26 := by
          have := pow_le_pow_right₀ hn (Nat.mul_le_mul_left 7 hr)
          have := pow_le_pow_right₀ hn hj
          gcongr
      _ = _ := by rw [hm]; ring
  refine ⟨(m : ℝ), Nat.cast_nonneg _, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [card_sites H.std, eventually_one_le_natCast] with n h hn
    have hm' : (3 : ℝ) ≤ (m : ℝ) := by rw [hm]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
    exact h.trans (Real.rpow_le_rpow_of_exponent_le hn hm')
  · filter_upwards [L.crude gA, hbig, eventually_one_le_natCast] with n h h2 hn v s ω r hr
    exact (h v s ω _ (H.ent.abs_le_one n ω s.1 s.2) r).trans
      (key n _ r 12 hn hr (by norm_num) (cJ_nonneg r) ((hsc r hr).1.trans h2))
  · filter_upwards [L.crude gY, hbig, eventually_one_le_natCast] with n h h2 hn v s ω r hr
    exact (h v s ω _ (H.ent.abs_le_one n ω s.1 s.2) r).trans
      (key n _ r 26 hn hr le_rfl (cU_nonneg r) ((hsc r hr).2.trans h2))
  · filter_upwards [L.crude gY, hbig, eventually_one_le_natCast] with n h h2 hn v ω
    rcases isEmpty_or_nonempty (Sx p n) with hS | ⟨⟨s⟩⟩
    · have h1 := U_decomp (B := B) (A := A) (z := z) (Z := Z) n v ω
      have h2 := U_cancel (B := B) (A := A) (z := z) (Z := Z) H.std n v ω
      rw [univ_eq_empty, sum_empty] at h1 h2
      rw [h1, zero_add, ← neg_neg (GU B A z Z n v ω), ← h2, neg_zero, norm_zero]
      positivity
    · have h1 := h v s ω _ (H.ent.abs_le_one n ω s.1 s.2) 0
      rw [iteratedDeriv_zero] at h1
      change ‖HYU B A z n v (replaceRealEntry (Z n ω) s.1 s.2 (Z n ω s.1 s.2))‖ ≤ _ at h1
      rw [replaceRealEntry_original] at h1
      refine h1.trans ((key n _ 0 26 hn (Nat.zero_le _) le_rfl (cU_nonneg 0)
        ((hsc 0 (Nat.zero_le _)).2.trans h2)).trans_eq' ?_)
      simp
  · filter_upwards [H.avP, eventually_one_le_natCast] with n hP hn v
    have P := hP v.1
    have hn0 : (0 : ℝ) < n := lt_of_lt_of_le one_pos hn
    have hh := P.h_pos
    have hr := P.r_nonneg
    have hm' : -(m : ℝ) ≤ -(1 / 2) := by rw [hm]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
    calc (n : ℝ) ^ (-(m : ℝ)) ≤ (n : ℝ) ^ (-(1 / 2) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn hm'
      _ ≤ 1 * (χ n + rr z im_m φ n v.1) := by rw [one_mul]; linarith [P.h_le]
      _ ≤ _ := mul_le_mul_of_nonneg_right (one_le_pow₀ P.a_ge) (by linarith [P.x_nonneg])

variable [∀ n, IsProbabilityMeasure (μ n)]

/-- The sum of the norms of the ordinary and conjugated first-order
derivative sums, normalized by `n`, is dominated by `(1 + φ)⁴ rho2`. -/
theorem QAss.second_U (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) :
    SDom μ (U := Ux U p) (fun n v ω => sgnS (n : ℝ)⁻¹
      (fun s => aU B A z Z n v s ω (Z n ω s.1 s.2))
      (fun s => deriv (yU B A z Z n v s ω) (Z n ω s.1 s.2)))
      (fun n v _ => (1 + φ n v.1) ^ 4 * rho2 z im_m φ n v.1) := by
  have S := H.std
  have hφ : ∀ n (v : Ux U p n), 0 ≤ 1 + φ n v.1 := fun n v => by linarith [S.phi_nonneg n v.1]
  have t := (H.fo1.add H.fo2).det_mul (fun n _ => (n : ℝ)⁻¹)
    (fun n _ => inv_nonneg.mpr (Nat.cast_nonneg n))
  refine SDom.of_const_mul 2 (fun n v _ => mul_nonneg (pow_nonneg (hφ n v) 4)
    (S.rho2_nonneg n v.1)) ((t.mono_left fun n v ω => ?_).mono_right_ev ?_)
  · have hJ := J_symm (S.symm_B n) (S.symm_A n) (S.im_z n v.1) (Z n ω)
    have hJc : ((Jmat (B n) (A n) (z n v.1) (Z n ω)).map (starRingEnd ℂ))ᵀ =
        (Jmat (B n) (A n) (z n v.1) (Z n ω)).map (starRingEnd ℂ) := by
      rw [← Matrix.transpose_map, hJ]
    have hq : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
    unfold sgnS
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hq, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hq
    simp only [aU_at, yU_deriv S n v _ ω]
    simp only [Fintype.sum_prod_type]
    simp only [foTerm_conj]
    refine add_le_add ?_ ?_
    · unfold foTerm
      exact first_order_le _ _ _ _ _ _ _ _ _ _ (symm_JPJ _ hJ _ P1_symm) (symm_JPJ _ hJ _ P2_symm)
        _ _ _
    · exact first_order_le _ _ _ _ _ _ _ _ _ _ (symm_JPJ _ hJc _ P1_symm)
        (symm_JPJ _ hJc _ P2_symm) _ _ _
  · filter_upwards [eventually_natCast_pos] with n hn v ω
    have e := ninv_nrho S hn v.1
    rw [ninv_norm, Fintype.card_fin] at e
    refine le_of_eq ?_
    calc (n : ℝ)⁻¹ * ((1 + φ n v.1) ^ 4 * nrho z im_m φ n v.1 +
          (1 + φ n v.1) ^ 4 * nrho z im_m φ n v.1)
        = 2 * ((1 + φ n v.1) ^ 4 * ((n : ℝ)⁻¹ * nrho z im_m φ n v.1)) := by ring
      _ = _ := by rw [e]

omit [∀ n, IsProbabilityMeasure (μ n)] in
/-- `√(nϱ²) = √n ϱ`, `nϱ² = n ϱ²`, `√n n^{-1/2} = 1`. -/
theorem nrho_forms (S : Standing μ p B A Z z PiD im_m φ K) {n : ℕ} (hn : (0 : ℝ) < n) (u : U n) :
    √(nrho z im_m φ n u) = √(n : ℝ) * rr z im_m φ n u ∧
      nrho z im_m φ n u = n * rr z im_m φ n u ^ 2 ∧
      √(n : ℝ) * (n : ℝ) ^ (-(1 / 2) : ℝ) = 1 := by
  have e1 : nrho z im_m φ n u = n * rr z im_m φ n u ^ 2 := nrho_eq S hn u
  refine ⟨?_, e1, ?_⟩
  · rw [e1, Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (x := rr z im_m φ n u)
      (Real.sqrt_nonneg _)]
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn]; norm_num

/-- **The higher cumulants**: `𝒲 ≺ Φ^{w+1}` for every pattern, `k ≥ 2`. -/
theorem QAss.higherU (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) (e k : ℕ) (he : 1 ≤ e)
    (hk : 2 ≤ k) (κ : Fin (2 * e) → ℕ) (hκ : κ ∈ piAntidiag (univ : Finset (Fin (2 * e))) k) :
    SDom μ (famW he (fun n (_ : Ux U p n) => cZ χ k n) (dAU B A Z z) (dYU B A Z z) κ)
      (fun n v _ => PhiT z im_m φ χ n v.1 ^ ((act κ).card + 1)) := by
  have S := H.std
  obtain ⟨C, hC0, h1, -, -, h4, -⟩ := H.polyU k
  have SD : SiteData μ (fun n (_ : Ux U p n) => cZ χ k n) (dAU B A Z z) (dYU B A Z z)
      (fun n v ω => ‖Uv B A z Z n v ω‖) C :=
    { C_nonneg := hC0
      c_nonneg := fun n _ => H.ent.cZ_nonneg k n
      c_le := fun n _ => H.ent.cZ_le k n
      card := h1
      dA_nonneg := fun _ _ _ _ _ => norm_nonneg _
      dY_nonneg := fun _ _ _ _ _ => norm_nonneg _
      dA_meas := fun n v s r => (meas_line H.ent s (HAU_contDiff S n v s) r).norm
      dY_meas := fun n v s l => (meas_line H.ent s (HYU_contDiff S n v) l).norm
      Y_meas := fun n v => (measurable_of_matrix (H.ent.meas n)
        (HYU_contDiff S n v).continuous).aestronglyMeasurable.norm
      Y_nonneg := fun _ _ _ => norm_nonneg _
      dY_zero := fun n v s ω => by rw [dYU, iteratedDeriv_zero, U_at_entry]
      Y_le := h4 }
  have SB := H.siteBoundsU
  have hψ : ∀ (n : ℕ) (v : Ux U p n) (ω : Ω n) (j : ℕ), 0 ≤ PhiT z im_m φ χ n v.1 ^ j :=
    fun n v _ j => pow_nonneg (H.PhiT_pos n v.1) j
  by_cases hw : (act κ).card + 2 ≤ k
  · refine (higher_cumulants_ii SD SB he hκ).mono_right_ev ?_
    filter_upwards [H.avP, eventually_natCast_pos] with n hP hn v ω
    obtain ⟨e1, -, e3⟩ := nrho_forms S hn v.1
    unfold cZ PhiT
    rw [e1]
    exact (hP v.1).an_gen e3 hw
  · have hw' : k - 1 ≤ (act κ).card := by omega
    rcases higher_cumulants_ii_cases SD SB he hk hκ hw' with
      ⟨-, hc, h⟩ | ⟨-, hc, h⟩ | ⟨-, hc, h⟩
    · rw [hc]
      refine h.mono_right_ev ?_
      filter_upwards [H.avP, eventually_natCast_pos] with n hP hn v ω
      obtain ⟨e1, e2, e3⟩ := nrho_forms S hn v.1
      unfold cZ PhiT
      rw [e1, e2]
      exact (hP v.1).an_c0 e3 hk
    · rw [hc, Nat.sub_add_cancel (by omega : 1 ≤ k)]
      refine h.mono_right_ev ?_
      filter_upwards [H.avP, eventually_natCast_pos] with n hP hn v ω
      obtain ⟨-, e2, e3⟩ := nrho_forms S hn v.1
      unfold cZ PhiT
      rw [e2]
      exact (hP v.1).an_c1 e3 hk
    · rw [hc, Nat.sub_add_cancel (by omega : 1 ≤ k)]
      refine h.mono_right_ev ?_
      filter_upwards [H.avP, eventually_natCast_pos] with n hP hn v ω
      obtain ⟨-, e2, e3⟩ := nrho_forms S hn v.1
      unfold cZ PhiT
      rw [e2]
      exact (hP v.1).an_c2 e3 hk

/-- The bilinear form of `Υ°` is stochastically dominated by
`PhiT = (1 + φ)³ (χ + √rho2)`, uniformly over the spectral and unit-ball vector labels. -/
theorem QAss.aniso_bound (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) :
    SDom μ (fun n (v : Ux U p n) ω => ‖Uv B A z Z n v ω‖)
      (fun n v _ => PhiT z im_m φ χ n v.1) := by
  have S := H.std
  have E := H.ent
  have hX := E.cumExp
  have L := H.lineEnvU
  obtain ⟨-, -, gE⟩ := H.growth_U
  have mY0 : ∀ n (v : Ux U p n), AEStronglyMeasurable (Uv B A z Z n v) (μ n) := fun n v =>
    (measurable_of_matrix (E.meas n) (HYU_contDiff S n v).continuous).aestronglyMeasurable
  have D : StepData2 μ (aU B A z Z) (yU B A z Z) (fun n s ω => Z n ω s.1 s.2) (Uv B A z Z)
      (GU B A z Z) (kpZ μ Z) (cZ χ) (fun n v => PhiT z im_m φ χ n v.1) :=
    { decomp := fun n v ω => U_decomp n v ω
      cancel := fun n v ω => U_cancel S n v ω
      at_entry := fun n v s ω => U_at_entry n v s ω
      smooth_a := fun k n v s ω => line_contDiff (HAU_contDiff S n v s) (Z n ω) s.1 s.2 k
      smooth_Y := fun k n v s ω => line_contDiff (HYU_contDiff S n v) (Z n ω) s.1 s.2 k
      meas_ξ := fun n s => (E.meas n s.1 s.2).aestronglyMeasurable
      meas_a := fun k n v s => meas_line E s (HAU_contDiff S n v s) k
      meas_Y := fun k n v s => meas_line E s (HYU_contDiff S n v) k
      meas_Y₀ := mY0
      bdd_ξ := Eventually.of_forall fun n s ω => E.abs_le_one n ω s.1 s.2
      bdd := fun k => H.polyU k
      all_moments := fun k _ n v => by
        obtain ⟨C, hC⟩ := U_bounded S E n v
        refine Integrable.of_bound ((mY0 n v).norm.pow _) (C ^ (2 * k))
          (Eventually.of_forall fun ω => ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hC ω) _
      ψ_nonneg := fun n v => H.PhiT_pos n v.1
      c_nonneg := E.cZ_nonneg
      c_le := E.cZ_le
      kp_one := E.kp_one
      kp_le := fun k hk => ⟨_, Ccum_nonneg E.C4_nonneg (k + 1), E.kp_le k hk⟩
      second := H.second_U.mono_right fun n v ω => by
        have h1 : 1 ≤ 1 + φ n v.1 := by linarith [S.phi_nonneg n v.1]
        have hr := Real.sqrt_nonneg (rho2 z im_m φ n v.1)
        have hx := E.χ_nonneg n
        rw [← rr_sq S n v.1]
        unfold PhiT
        rw [mul_pow, ← pow_mul]
        exact mul_le_mul (pow_le_pow_right₀ h1 (by norm_num))
          (pow_le_pow_left₀ hr (by unfold rr; linarith) 2) (sq_nonneg _)
          (pow_nonneg (by linarith) _)
      higher := fun e k he hk κ hκ => H.higherU e k he hk κ hκ
      remainder := fun e he D hD => by
        obtain ⟨l, hl1, hr⟩ := L.remainder hX (gE e he) (cWp_nonneg cJ_nonneg cU_nonneg e)
          (fun n v s => HEU_contDiff S e n v s) hD
        refine ⟨l, hl1, ?_⟩
        filter_upwards [hr] with n h v
        refine (le_of_eq (sum_congr rfl fun s _ => ?_)).trans (h v)
        simp only [aU, yU, HEU, replaceRealEntry_original] }
  exact D.dom

/-! ### From `Υ°` to `Υ` -/

omit [∀ n, IsProbabilityMeasure (μ n)] in
/-- The bilinear form of `Γ_o[J] J` is `n⁻¹` times the sum of the bilinear forms of `P₁ J P₂ J` and
`P₂ J P₁ J`. -/
theorem Gamo_entry_eq (S : Standing μ p B A Z z PiD im_m φ K) (n : ℕ) (v : Ux U p n) (ω : Ω n) :
    v.2.1.1 ⬝ᵥ ((Gamo (Jmat (B n) (A n) (z n v.1) (Z n ω)) * Jmat (B n) (A n) (z n v.1) (Z n ω)) *ᵥ
      v.2.2.1) = ninv (Fin n) *
        (v.2.1.1 ⬝ᵥ ((P1 * Jmat (B n) (A n) (z n v.1) (Z n ω) * P2 *
          Jmat (B n) (A n) (z n v.1) (Z n ω) * 1) *ᵥ v.2.2.1) +
        v.2.1.1 ⬝ᵥ ((P2 * Jmat (B n) (A n) (z n v.1) (Z n ω) * P1 *
          Jmat (B n) (A n) (z n v.1) (Z n ω) * 1) *ᵥ v.2.2.1)) := by
  rw [Gamo_eq_proj, J_symm (S.symm_B n) (S.symm_A n) (S.im_z n v.1)]
  simp only [Matrix.smul_mul, Matrix.add_mul, Matrix.smul_mulVec, Matrix.add_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul, Matrix.mul_one]

/-- `(Γ_o[J] J)_{xy} ≺ ϱ²`. -/
theorem QAss.Gamo_entry (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) :
    SDom μ (U := Ux U p) (fun n v ω => ‖v.2.1.1 ⬝ᵥ ((Gamo (Jmat (B n) (A n) (z n v.1) (Z n ω)) *
      Jmat (B n) (A n) (z n v.1) (Z n ω)) *ᵥ v.2.2.1)‖)
      (fun n v _ => rho2 z im_m φ n v.1) := by
  have S := H.std
  have p1 := H.prod_gen (W := Ux U p) (fun n (v : Ux U p n) => v.1) (fun n (v : Ux U p n) => v.2.1)
    (fun n (v : Ux U p n) => v.2.2) (fun n (_ : Ux U p n) => P1B n) (fun n (_ : Ux U p n) => P2B n)
    (fun n (_ : Ux U p n) => oneB n)
  have p2 := H.prod_gen (W := Ux U p) (fun n (v : Ux U p n) => v.1) (fun n (v : Ux U p n) => v.2.1)
    (fun n (v : Ux U p n) => v.2.2) (fun n (_ : Ux U p n) => P2B n) (fun n (_ : Ux U p n) => P1B n)
    (fun n (_ : Ux U p n) => oneB n)
  have t := (p1.add p2).det_mul (fun n _ => ‖ninv (Fin n)‖) (fun _ _ => norm_nonneg _)
  refine SDom.of_const_mul 2 (fun n v _ => S.rho2_nonneg n v.1)
    ((t.mono_left fun n v ω => ?_).mono_right_ev ?_)
  · rw [Gamo_entry_eq S, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
  · filter_upwards [eventually_natCast_pos] with n hn v ω
    have e := ninv_nrho S hn v.1
    refine le_of_eq ?_
    rw [← two_mul, mul_left_comm, e]

/-- The full bilinear fluctuation is stochastically dominated by `PhiT`,
uniformly over the spectral and unit-ball vector labels. -/
theorem QAss.aniso_Ups (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) :
    SDom μ (fun n (v : Ux U p n) ω => ‖UpsU B A z Z n v ω‖)
      (fun n v _ => PhiT z im_m φ χ n v.1) := by
  have S := H.std
  refine SDom.of_const_mul 2 (fun n v _ => H.PhiT_pos n v.1)
    (((H.aniso_bound.add H.Gamo_entry).mono_left fun n v ω => ?_).mono_right_ev ?_)
  · have e : UpsU B A z Z n v ω = Uv B A z Z n v ω - v.2.1.1 ⬝ᵥ
        ((Gamo (Jmat (B n) (A n) (z n v.1) (Z n ω)) * Jmat (B n) (A n) (z n v.1) (Z n ω)) *ᵥ
          v.2.2.1) := by
      rw [UpsU, Uv, HYU, Upso_eq, Matrix.add_mulVec, dotProduct_add]
      ring
    rw [e]
    exact norm_sub_le _ _
  · filter_upwards [H.rho_le] with n hρ v ω
    have hr1 : rr z im_m φ n v.1 ≤ 1 := Real.sqrt_le_one.mpr (hρ v.1)
    have hr0 := Real.sqrt_nonneg (rho2 z im_m φ n v.1)
    have h2 : rho2 z im_m φ n v.1 ≤ rr z im_m φ n v.1 := by
      rw [← rr_sq S n v.1]; unfold rr at hr1 ⊢; nlinarith
    have h3 : rr z im_m φ n v.1 ≤ PhiT z im_m φ χ n v.1 := by
      unfold PhiT
      have h1 : 1 ≤ (1 + φ n v.1) ^ 3 := one_le_pow₀ (by linarith [S.phi_nonneg n v.1])
      have := H.ent.χ_nonneg n
      unfold rr at hr0 ⊢
      nlinarith
    linarith

/-- For a model with truncated entries, the full bilinear fluctuation
has scale `PhiT` under the eventual bounds on `rho2`, support decay, and height. -/
theorem Model.aniso_Ups (H : Model μ p B A Z z φ K) (E : Entries μ p Z χ C4 cχ)
    (hρ : ∀ᶠ n : ℕ in atTop, ∀ u,
      rho2 z (fun n u => (mdet (B n) (A n) (z n u)).im) φ n u ≤ 1)
    (hs : ∀ᶠ n : ℕ in atTop, ∀ u, (1 + φ n u) * χ n ≤ (n : ℝ) ^ (-cχ))
    (hη : ∀ᶠ n : ℕ in atTop, ∀ u, (n : ℝ)⁻¹ ≤ (z n u).im) :
    SDom μ (fun n (v : Ux U p n) ω => ‖UpsU B A z Z n v ω‖)
      (fun n v _ => PhiT z (fun n u => (mdet (B n) (A n) (z n u)).im) φ χ n v.1) :=
  QAss.aniso_Ups (KL := 4 * K)
    { std := H.standing, ent := E, one_le_KL := by linarith [H.one_le], norm_L0 := H.norm_L0
      rho_le := hρ, small := hs, eta := hη }

end Stoch

end AnisotropicLocalLaws
