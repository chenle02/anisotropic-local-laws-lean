import AnisotropicLocalLaws.Fluctuation.Remainder

/-! # A quadratic fluctuation estimate by self-improvement

`Q_decomp` and `Q_cancel` give the entry decomposition and covariance cancellation.
`QAss.step` improves an assumed bound at scale `λ` to the scale `√(XiQ λ)`.
`QAss.Q_bounds_ii` gives domination by `(1 + φ)⁴ (χ + √rho2)³`
under the scalar cumulant-expansion hypothesis.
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

/-- `n⁻¹ (J F Γ[J] J + J Γ[J F] J)_{xy}`. -/
noncomputable def GQ (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ) (A : ∀ n, Matrix (Fin n) (Fin n) ℝ)
    (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ) (z : ∀ n, U n → ℂ) (n : ℕ) (v : Vx U p n)
    (ω : Ω n) : ℂ :=
  ninv (Fin n) * (v.2.1.1.1 ⬝ᵥ ((Jmat (B n) (A n) (z n v.1) (Z n ω) * v.2.2.1 *
    Gam (Jmat (B n) (A n) (z n v.1) (Z n ω)) * Jmat (B n) (A n) (z n v.1) (Z n ω) +
    Jmat (B n) (A n) (z n v.1) (Z n ω) * Gam (Jmat (B n) (A n) (z n v.1) (Z n ω) * v.2.2.1) *
      Jmat (B n) (A n) (z n v.1) (Z n ω)) *ᵥ v.2.1.2.1))

omit [∀ n, MeasurableSpace (Ω n)] in
/-- `Q_{xy} = ∑ z_{μi} n⁻¹ s_{μi} + G`. -/
theorem Q_decomp (n : ℕ) (v : Vx U p n) (ω : Ω n) :
    Qxy B A Z z n v ω = ∑ s : Sx p n, (Z n ω s.1 s.2 : ℂ) * aF B A Z z n v s ω (Z n ω s.1 s.2) +
      GQ B A Z z n v ω := by
  have h : Qmat (B n) (A n) (z n v.1) v.2.2.1 (Z n ω) = ninv (Fin n) •
      ((∑ s : Sx p n, (Z n ω s.1 s.2 : ℂ) • (Jmat (B n) (A n) (z n v.1) (Z n ω) *
        (v.2.2.1 * Dmat s.1 s.2) * Jmat (B n) (A n) (z n v.1) (Z n ω))) +
      (Jmat (B n) (A n) (z n v.1) (Z n ω) * v.2.2.1 * Gam (Jmat (B n) (A n) (z n v.1) (Z n ω)) *
          Jmat (B n) (A n) (z n v.1) (Z n ω) +
        Jmat (B n) (A n) (z n v.1) (Z n ω) * Gam (Jmat (B n) (A n) (z n v.1) (Z n ω) * v.2.2.1) *
          Jmat (B n) (A n) (z n v.1) (Z n ω))) := by
    rw [Qmat, Xmat_eq_sum, Fintype.sum_prod_type]
    congr 1
    simp only [mul_add, add_mul, mul_sum, sum_mul, Matrix.mul_smul, Matrix.smul_mul, mul_assoc,
      add_assoc]
  unfold Qxy GQ
  rw [h, Matrix.smul_mulVec, dotProduct_smul, Matrix.add_mulVec, dotProduct_add, smul_add,
    smul_eq_mul, smul_eq_mul, Matrix.sum_mulVec, dotProduct_sum, mul_sum]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  rw [aF_eq]
  simp only [HA, replaceRealEntry_original]
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  ring

/-- The normalized sum of coefficient derivatives at the current entry
values equals the negative quadratic covariance term. -/
theorem Q_cancel (S : Standing μ p B A Z z PiD im_m φ K) (n : ℕ) (v : Vx U p n) (ω : Ω n) :
    ∑ s : Sx p n, (((n : ℝ)⁻¹ : ℝ) : ℂ) * deriv (aF B A Z z n v s ω) (Z n ω s.1 s.2) =
      -GQ B A Z z n v ω := by
  have hB := S.symm_B n
  have hA := S.symm_A n
  have hz := S.im_z n v.1
  have hc := cancellation_c (F := v.2.2.1) hB hA hz (Z n ω)
  have hn : (((n : ℝ)⁻¹ : ℝ) : ℂ) = ninv (Fin n) := by rw [ninv, Fintype.card_fin]; push_cast; rfl
  have hd : ∀ s : Sx p n, deriv (aF B A Z z n v s ω) (Z n ω s.1 s.2) = ninv (Fin n) *
      (v.2.1.1.1 ⬝ᵥ (deriv (fun t => Jmat (B n) (A n) (z n v.1) (replaceRealEntry (Z n ω) s.1 s.2 t) *
        v.2.2.1 * Dmat s.1 s.2 * Jmat (B n) (A n) (z n v.1) (replaceRealEntry (Z n ω) s.1 s.2 t))
        (Z n ω s.1 s.2) *ᵥ v.2.1.2.1)) := by
    intro s
    have hJ := fun k => J_contDiff hB hA hz (Z n ω) s.1 s.2 k
    have hM : ∀ k : ℕ, ContDiff ℝ k (fun t => Jmat (B n) (A n) (z n v.1)
        (replaceRealEntry (Z n ω) s.1 s.2 t) * v.2.2.1 * Dmat s.1 s.2 *
          Jmat (B n) (A n) (z n v.1) (replaceRealEntry (Z n ω) s.1 s.2 t)) := fun k =>
      (((hJ k).mul contDiff_const).mul contDiff_const).mul (hJ k)
    have h1 := form_iteratedDeriv hM v.2.1.1.1 v.2.1.2.1 1 (Z n ω s.1 s.2)
    rw [iteratedDeriv_one, iteratedDeriv_one] at h1
    have hf : Differentiable ℝ (fun t => v.2.1.1.1 ⬝ᵥ ((Jmat (B n) (A n) (z n v.1)
        (replaceRealEntry (Z n ω) s.1 s.2 t) * v.2.2.1 * Dmat s.1 s.2 *
          Jmat (B n) (A n) (z n v.1) (replaceRealEntry (Z n ω) s.1 s.2 t)) *ᵥ v.2.1.2.1)) :=
      ((matrixBilinearCLM v.2.1.1.1 v.2.1.2.1).contDiff.comp (hM 1)).differentiable (by simp)
    have e : aF B A Z z n v s ω = fun t => ninv (Fin n) * (v.2.1.1.1 ⬝ᵥ ((Jmat (B n) (A n) (z n v.1)
        (replaceRealEntry (Z n ω) s.1 s.2 t) * v.2.2.1 * Dmat s.1 s.2 *
          Jmat (B n) (A n) (z n v.1) (replaceRealEntry (Z n ω) s.1 s.2 t)) *ᵥ v.2.1.2.1)) := by
      funext t; simp only [aF, mul_assoc]
    rw [e, deriv_const_mul _ (hf _), h1]
  simp only [hd, hn]
  have h2 := congrArg (fun M => ninv (Fin n) * (v.2.1.1.1 ⬝ᵥ (M *ᵥ v.2.1.2.1))) hc
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sum_mulVec, dotProduct_sum]
    at h2
  rw [← mul_sum, ← mul_sum, Fintype.sum_prod_type, h2, GQ]
  have e : ∀ X Y : Matrix (Ix p n) (Ix p n) ℂ, -X - Y = -(X + Y) := fun X Y => by abel
  rw [e, Matrix.neg_mulVec, dotProduct_neg, mul_neg]

/-- `Q` is bounded for each fixed `n`. -/
theorem Q_bounded (S : Standing μ p B A Z z PiD im_m φ K) (E : Entries μ p Z χ C4 cχ) (n : ℕ)
    (v : Vx U p n) : ∃ C : ℝ, ∀ ω, ‖Qxy B A Z z n v ω‖ ≤ C := by
  have hc : Continuous fun r : Sx p n → ℝ => HY B A z n v (matOf r) :=
    (Q_contDiff_matrix v.2.2.1 v.2.1.1.1 v.2.1.2.1 (S.symm_B n) (S.symm_A n)
      (S.im_z n v.1)).continuous.comp matOf_continuous
  have hK : IsCompact (Set.pi Set.univ fun _ : Sx p n => Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  exact ⟨C, fun ω => hC (fun s => Z n ω s.1 s.2) fun s _ => abs_le.mp (E.abs_le_one n ω s.1 s.2)⟩

/-- `‖Q_{xy}‖ ≤ n^{39}` for large `n`. -/
theorem QAss.Q_crude (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) :
    ∀ᶠ n : ℕ in atTop, ∀ (v : Vx U p n) (ω : Ω n), ‖Qxy B A Z z n v ω‖ ≤ (n : ℝ) ^ 39 := by
  filter_upwards [H.crude, eventually_ge_atTop (Nat.ceil (cQ 0))] with n hC hn v ω
  have hn' : cQ 0 ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  rcases isEmpty_or_nonempty (Sx p n) with h | ⟨⟨s⟩⟩
  · have h1 := Q_decomp (B := B) (A := A) (Z := Z) (z := z) n v ω
    have h2 := Q_cancel H.std n v ω
    rw [univ_eq_empty, sum_empty] at h1 h2
    rw [h1, zero_add, ← neg_neg (GQ B A Z z n v ω), ← h2, neg_zero, norm_zero]
    positivity
  · have h1 := (hC v s ω _ (H.ent.abs_le_one n ω s.1 s.2) 0).2.1
    rw [iteratedDeriv_zero, yF_eq'] at h1
    simp only [replaceRealEntry_original, pow_zero, mul_one] at h1
    refine h1.trans ((mul_le_mul_of_nonneg_right hn' (by positivity)).trans (le_of_eq (by ring)))

variable [∀ n, IsProbabilityMeasure (μ n)]

omit [∀ n, IsProbabilityMeasure (μ n)] in
theorem meas_line {n : ℕ} (E : Entries μ p Z χ C4 cχ) (s : Sx p n)
    {G : Matrix (Fin n) (Fin (p n)) ℝ → ℂ} (hG : ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞)) G) (k : ℕ) :
    AEStronglyMeasurable (fun ω => iteratedDeriv k
      (fun r => G (replaceRealEntry (Z n ω) s.1 s.2 r)) (Z n ω s.1 s.2)) (μ n) := by
  simp only [iteratedDeriv_line hG, replaceRealEntry_original]
  exact (measurable_of_matrix (E.meas n)
    (lineDk_contDiff hG s.1 s.2 k).continuous).aestronglyMeasurable

/-- `√(Ξλ)`. -/
noncomputable def psiQ (z : ∀ n, U n → ℂ) (im_m φ : ∀ n, U n → ℝ) (χ : ℕ → ℝ)
    (lam : ∀ n, U n → ℝ) (n : ℕ) (v : Vx U p n) : ℝ := √(XiQ z im_m φ χ n v.1 * lam n v.1)

omit [∀ n, IsProbabilityMeasure (μ n)] in
theorem QAss.Xi_nonneg (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) (n : ℕ) (u : U n) :
    0 ≤ XiQ z im_m φ χ n u :=
  (pow_nonneg (Real.sqrt_nonneg _) 3).trans (rho_cube_le_Xi H.std H.ent.χ_nonneg n u)

omit [∀ n, IsProbabilityMeasure (μ n)] in
/-- The target scale `XiQ` is eventually at least `n⁻²`, uniformly in the spectral labels. -/
theorem QAss.Xi_low (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) :
    ∀ᶠ n : ℕ in atTop, ∀ u, (n : ℝ) ^ (-(2 : ℝ)) ≤ XiQ z im_m φ χ n u := by
  filter_upwards [eventually_one_le_natCast] with n hn u
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le one_pos hn
  have h1 : 1 ≤ (1 + φ n u) ^ 4 := one_le_pow₀ (by linarith [H.std.phi_nonneg n u])
  have hr := Real.sqrt_nonneg (rho2 z im_m φ n u)
  have hh : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := (Real.rpow_pos_of_pos hn0 _).le
  have h2 : ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 3 ≤ (χ n + √(rho2 z im_m φ n u)) ^ 3 :=
    pow_le_pow_left₀ hh (by linarith [H.ent.low n]) 3
  calc (n : ℝ) ^ (-(2 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 2 : ℝ) * (3 : ℕ)) :=
        Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
    _ = ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 3 := by rw [Real.rpow_mul hn0.le, Real.rpow_natCast]
    _ ≤ _ := h2
    _ ≤ _ := le_mul_of_one_le_left ((pow_nonneg hh 3).trans h2) h1

omit [∀ n, IsProbabilityMeasure (μ n)] in
theorem QAss.params (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) {lam : ∀ n, U n → ℝ}
    (hl : ∀ n u, XiQ z im_m φ χ n u ≤ lam n u) :
    ∀ᶠ n : ℕ in atTop, ∀ v : Vx U p n, Params (n : ℝ) ((n : ℝ) ^ (-(1 / 2) : ℝ)) (χ n)
      (√(rho2 z im_m φ n v.1)) (1 + φ n v.1) (XiQ z im_m φ χ n v.1) (lam n v.1)
      (psiQ z im_m φ χ lam n v) := by
  filter_upwards [H.rho_le, H.small, eventually_one_le_natCast] with n h1 h2 hn v
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le one_pos hn
  have hX := H.Xi_nonneg n v.1
  exact
    { h_nonneg := (Real.rpow_pos_of_pos hn0 _).le
      hN := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
        norm_num
        rw [Real.rpow_neg_one, inv_mul_cancel₀ hn0.ne']
      h_le := H.ent.low n
      ρ_nonneg := Real.sqrt_nonneg _
      ρ_le := Real.sqrt_le_one.mpr (h1 v.1)
      a_ge := by linarith [H.std.phi_nonneg n v.1]
      aχ := (h2 v.1).trans (Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith [H.ent.c_pos]))
      Xi_eq := rfl
      Xi_le := hl n v.1
      ψ_nonneg := Real.sqrt_nonneg _
      ψ_sq := Real.sq_sqrt (mul_nonneg hX (hX.trans (hl n v.1))) }

omit [∀ n, IsProbabilityMeasure (μ n)] in
/-- All polynomial bounds, with one exponent. -/
theorem QAss.poly (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) {lam : ∀ n, U n → ℝ}
    (hl : ∀ n u, XiQ z im_m φ χ n u ≤ lam n u) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    (∀ᶠ n : ℕ in atTop, (Fintype.card (Sx p n) : ℝ) ≤ (n : ℝ) ^ C) ∧
    (∀ᶠ n : ℕ in atTop, ∀ (v : Vx U p n) (s : Sx p n) ω, ∀ r ≤ k,
      ‖iteratedDeriv r (aF B A Z z n v s ω) (Z n ω s.1 s.2)‖ ≤ (n : ℝ) ^ C) ∧
    (∀ᶠ n : ℕ in atTop, ∀ (v : Vx U p n) (s : Sx p n) ω, ∀ r ≤ k,
      ‖iteratedDeriv r (yF B A Z z n v s ω) (Z n ω s.1 s.2)‖ ≤ (n : ℝ) ^ C) ∧
    (∀ᶠ n : ℕ in atTop, ∀ (v : Vx U p n) ω, ‖Qxy B A Z z n v ω‖ ≤ (n : ℝ) ^ C) ∧
    ∀ᶠ n : ℕ in atTop, ∀ v : Vx U p n, (n : ℝ) ^ (-C) ≤ psiQ z im_m φ χ lam n v := by
  set m : ℕ := 7 * k + 39 with hm
  set c := ∑ r ∈ range (k + 1), (cS r + cQ r) with hc
  have hsc : ∀ r ≤ k, cS r ≤ c ∧ cQ r ≤ c := fun r hr => by
    have h := single_le_sum (f := fun r => cS r + cQ r)
      (fun r _ => add_nonneg (cS_nonneg r) (cQ_nonneg r)) (mem_range.mpr (Nat.lt_succ_of_le hr))
    have h1 := cS_nonneg r
    have h2 := cQ_nonneg r
    change cS r + cQ r ≤ c at h
    exact ⟨by linarith, by linarith⟩
  have hbig : ∀ᶠ n : ℕ in atTop, c ≤ n := by
    filter_upwards [eventually_ge_atTop (Nat.ceil c)] with n hn
    exact (Nat.le_ceil c).trans (by exact_mod_cast hn)
  have key : ∀ (n : ℕ) (x : ℝ) (r j : ℕ), (1 : ℝ) ≤ n → r ≤ k → j ≤ 38 → 0 ≤ x → x ≤ n →
      x * ((n : ℝ) ^ 7) ^ r * (n : ℝ) ^ j ≤ (n : ℝ) ^ (m : ℝ) := by
    intro n x r j hn hr hj hx hxn
    rw [Real.rpow_natCast, ← pow_mul]
    calc _ ≤ (n : ℝ) * (n : ℝ) ^ (7 * k) * (n : ℝ) ^ 38 := by
          have := pow_le_pow_right₀ hn (Nat.mul_le_mul_left 7 hr)
          have := pow_le_pow_right₀ hn hj
          gcongr
      _ = _ := by rw [hm]; ring
  refine ⟨(m : ℝ), Nat.cast_nonneg _, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [card_sites H.std, eventually_one_le_natCast] with n h hn
    exact h.trans (Real.rpow_le_rpow_of_exponent_le hn (by rw [hm]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]))
  · filter_upwards [H.crude, hbig, eventually_one_le_natCast] with n h h2 hn v s ω r hr
    exact ((h v s ω _ (H.ent.abs_le_one n ω s.1 s.2) r).1).trans
      (key n _ r 24 hn hr (by norm_num) (cS_nonneg r) ((hsc r hr).1.trans h2))
  · filter_upwards [H.crude, hbig, eventually_one_le_natCast] with n h h2 hn v s ω r hr
    exact ((h v s ω _ (H.ent.abs_le_one n ω s.1 s.2) r).2.1).trans
      (key n _ r 38 hn hr le_rfl (cQ_nonneg r) ((hsc r hr).2.trans h2))
  · filter_upwards [H.Q_crude, eventually_one_le_natCast] with n h hn v ω
    rw [Real.rpow_natCast]
    exact (h v ω).trans (pow_le_pow_right₀ hn (by omega))
  · filter_upwards [H.Xi_low, H.params hl, eventually_one_le_natCast] with n h h2 hn v
    have P := h2 v
    refine le_trans ?_ ((h v.1).trans (psi_pow P.basic.2.1 P.Xi_le P.ψ_nonneg P.ψ_sq).1)
    exact Real.rpow_le_rpow_of_exponent_le hn (by
      rw [hm]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k])

/-- **The self-improving step**: `Q ≺ λ` implies `Q ≺ (Ξλ)^{1/2}`. -/
theorem QAss.step (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) (hX : CumExp μ p Z χ)
    {lam : ∀ n, U n → ℝ} (hl : ∀ n u, XiQ z im_m φ χ n u ≤ lam n u)
    (hQ : SDom μ (fun n (v : Vx U p n) ω => ‖Qxy B A Z z n v ω‖) (fun n v _ => lam n v.1)) :
    SDom μ (fun n (v : Vx U p n) ω => ‖Qxy B A Z z n v ω‖)
      (fun n v _ => psiQ z im_m φ χ lam n v) := by
  have S := H.std
  have E := H.ent
  have hX0 := H.Xi_nonneg
  have hHA : ∀ n (v : Vx U p n) (s : Sx p n),
      ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞)) (HA B A z n v s) := fun n v s =>
    s_contDiff_matrix v.2.1.1.1 v.2.1.2.1 (S.symm_B n) (S.symm_A n) (S.im_z n v.1)
      (ninv (Fin n)) (v.2.2.1 * Dmat s.1 s.2)
  have hHY : ∀ n (v : Vx U p n), ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞)) (HY B A z n v) := fun n v =>
    Q_contDiff_matrix v.2.2.1 v.2.1.1.1 v.2.1.2.1 (S.symm_B n) (S.symm_A n) (S.im_z n v.1)
  have mY0 : ∀ n (v : Vx U p n), AEStronglyMeasurable (Qxy B A Z z n v) (μ n) := fun n v =>
    (measurable_of_matrix (E.meas n) (hHY n v).continuous).aestronglyMeasurable
  have mA : ∀ (k n : ℕ) (v : Vx U p n) (s : Sx p n), AEStronglyMeasurable
      (fun ω => iteratedDeriv k (aF B A Z z n v s ω) (Z n ω s.1 s.2)) (μ n) := fun k n v s =>
    meas_line E s (hHA n v s) k
  have mY : ∀ (k n : ℕ) (v : Vx U p n) (s : Sx p n), AEStronglyMeasurable
      (fun ω => iteratedDeriv k (yF B A Z z n v s ω) (Z n ω s.1 s.2)) (μ n) := fun k n v s =>
    meas_line E s (hHY n v) k
  have SB := siteBounds_Q S H.one_le_KL H.norm_L0 H.rho_le E.χ_nonneg hl hQ
  have at0 : ∀ n (v : Vx U p n) (s : Sx p n) (ω : Ω n),
      yF B A Z z n v s ω (Z n ω s.1 s.2) = Qxy B A Z z n v ω := fun n v s ω => by
    rw [yF_eq']; simp only [replaceRealEntry_original]; rfl
  have D : StepData μ (aF B A Z z) (yF B A Z z) (fun n s ω => Z n ω s.1 s.2) (Qxy B A Z z)
      (GQ B A Z z) (kpZ μ Z) (cZ χ) (psiQ z im_m φ χ lam) :=
    { decomp := fun n v ω => Q_decomp n v ω
      cancel := fun n v ω => Q_cancel S n v ω
      at_entry := at0
      smooth_a := fun k n v s ω => line_contDiff (hHA n v s) (Z n ω) s.1 s.2 k
      smooth_Y := fun k n v s ω => line_contDiff (hHY n v) (Z n ω) s.1 s.2 k
      meas_ξ := fun n s => (E.meas n s.1 s.2).aestronglyMeasurable
      meas_a := mA
      meas_Y := mY
      meas_Y₀ := mY0
      bdd_ξ := Eventually.of_forall fun n s ω => E.abs_le_one n ω s.1 s.2
      bdd := fun k => H.poly hl k
      all_moments := fun k _ n v => by
        obtain ⟨C, hC⟩ := Q_bounded S E n v
        refine Integrable.of_bound ((mY0 n v).norm.pow _) (C ^ (2 * k))
          (Eventually.of_forall fun ω => ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hC ω) _
      ψ_nonneg := fun n v => Real.sqrt_nonneg _
      c_nonneg := E.cZ_nonneg
      c_le := E.cZ_le
      kp_one := E.kp_one
      kp_le := fun k hk => ⟨_, Ccum_nonneg E.C4_nonneg (k + 1), E.kp_le k hk⟩
      second := by
        refine (SB.g0.det_mul (fun n _ => (n : ℝ)⁻¹)
          fun n _ => inv_nonneg.mpr (Nat.cast_nonneg n)).mono_right_ev ?_
        filter_upwards [eventually_natCast_pos] with n hn v _
        rw [psiQ, Real.sq_sqrt (mul_nonneg (hX0 n v.1) ((hX0 n v.1).trans (hl n v.1)))]
        exact le_of_eq (by field_simp)
      higher := fun e k he hk κ hκ => by
        obtain ⟨C, hC0, h1, -, -, h4, -⟩ := H.poly hl k
        have SD : SiteData μ (fun n (_ : Vx U p n) => cZ χ k n) (dAQ B A Z z) (dYQ B A Z z)
            (fun n v ω => ‖Qxy B A Z z n v ω‖) C :=
          { C_nonneg := hC0
            c_nonneg := fun n _ => E.cZ_nonneg k n
            c_le := fun n _ => E.cZ_le k n
            card := h1
            dA_nonneg := fun _ _ _ _ _ => norm_nonneg _
            dY_nonneg := fun _ _ _ _ _ => norm_nonneg _
            dA_meas := fun n v s r => (mA r n v s).norm
            dY_meas := fun n v s l => (mY l n v s).norm
            Y_meas := fun n v => (mY0 n v).norm
            Y_nonneg := fun _ _ _ => norm_nonneg _
            dY_zero := fun n v s ω => by rw [dYQ, iteratedDeriv_zero, at0]
            Y_le := h4 }
        exact QSite.counting he hk SD SB (H.params hl) (fun n v => Real.sqrt_nonneg _) hκ
      remainder := fun e he D hD => by
        obtain ⟨l, hl1, hr⟩ := H.remainder hX he hD
        refine ⟨l, hl1, ?_⟩
        filter_upwards [hr] with n h v
        refine (le_of_eq (sum_congr rfl fun s _ => ?_)).trans (h v)
        simp only [aF_eq, yF_eq', replaceRealEntry_original, HE] }
  exact D.dom

/-- Under the scalar cumulant expansion, the bilinear quadratic fluctuation
is stochastically dominated by `(1 + φ)⁴ (χ + √rho2)³`, uniformly over
unit-ball vectors and deterministic test matrices of norm at most one. -/
theorem QAss.Q_bounds_ii (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) (hX : CumExp μ p Z χ) :
    SDom μ (fun n (v : Vx U p n) ω => ‖Qxy B A Z z n v ω‖)
      (fun n v _ => (1 + φ n v.1) ^ 4 * (χ n + √(rho2 z im_m φ n v.1)) ^ 3) := by
  have S := H.std
  have hX0 := H.Xi_nonneg
  have hr0 := fun n (u : U n) => S.rho2_nonneg n u
  have hφ : ∀ n (u : U n), 0 ≤ 1 + φ n u := fun n u => by linarith [S.phi_nonneg n u]
  refine self_improve (fun n (v : Vx U p n) => v.1) (Xi := XiQ z im_m φ χ) (C := 6) hX0 ?_
    (fun lam h1 _ h3 => H.step hX h1 h3)
    (lam0 := fun n u => (1 + φ n u) * rho2 z im_m φ n u + XiQ z im_m φ χ n u)
    (fun n u => le_add_of_nonneg_left (mul_nonneg (hφ n u) (hr0 n u))) ?_ ?_
  · filter_upwards [H.Xi_low, eventually_one_le_natCast] with n h hn u
    exact (Real.rpow_le_rpow_of_exponent_le hn (by norm_num)).trans (h u)
  · filter_upwards [H.rho_le, H.small, eventually_ge_atTop 9] with n h1 h3 hn u
    have hn9 : (9 : ℝ) ≤ n := by exact_mod_cast hn
    have hn1 : (1 : ℝ) ≤ n := by linarith
    have hn0 : (0 : ℝ) < n := by linarith
    have hlow := H.ent.low n
    have hh : 0 < (n : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hn0 _
    have ha : 1 + φ n u ≤ n := by
      have e1 : (1 + φ n u) * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
        (mul_le_mul_of_nonneg_left hlow (hφ n u)).trans ((h3 u).trans
          (Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith [H.ent.c_pos])))
      have e2 : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by
        rw [← Real.rpow_add hn0]; norm_num
      have e3 : 1 + φ n u ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
        exact le_of_mul_le_mul_right (e1.trans (le_of_eq e2.symm)) hh
      exact e3.trans ((Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)).trans
        (Real.rpow_one _).le)
    have hρ1 := Real.sqrt_le_one.mpr (h1 u)
    have hρ0 := Real.sqrt_nonneg (rho2 z im_m φ n u)
    have hχ0 := H.ent.χ_nonneg n
    have hχ1 := H.ent.le_one n
    have e4 : XiQ z im_m φ χ n u ≤ (n : ℝ) ^ 4 * 2 ^ 3 := by
      unfold XiQ
      have := hφ n u
      gcongr
      linarith
    have e5 : (1 + φ n u) * rho2 z im_m φ n u ≤ (n : ℝ) ^ 4 := by
      calc _ ≤ (n : ℝ) * 1 := mul_le_mul ha (h1 u) (hr0 n u) hn0.le
        _ ≤ _ := by rw [mul_one]; exact le_self_pow₀ hn1 (by norm_num)
    have e6 : (n : ℝ) ^ (6 : ℝ) = (n : ℝ) ^ 6 := by norm_cast
    rw [e6]
    calc _ ≤ 9 * (n : ℝ) ^ 4 := by linarith
      _ ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ 4 := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = _ := by ring
  · refine ((S.Q_zero H.one_le_KL H.norm_L0).mono_right fun n v ω => ?_)
    exact le_add_of_nonneg_right (hX0 n v.1)

end Stoch

end AnisotropicLocalLaws
