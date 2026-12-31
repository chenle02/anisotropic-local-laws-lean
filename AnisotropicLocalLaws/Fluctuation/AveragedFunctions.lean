import AnisotropicLocalLaws.Fluctuation.GeneralRemainder
import AnisotropicLocalLaws.Fluctuation.QuadraticBound

/-! # Functions in the averaged moment argument

`Tcal_J_only` expresses the normalized tested fluctuation trace through the resolvent.
`T_decomp` gives its sitewise entry decomposition.
`T_cancel` identifies the normalized coefficient-derivative sum with the negative covariance trace.
`QAss.growth_T` and the smoothness results control these functions under entry replacement.
-/

open MeasureTheory Filter Finset ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

/-! ### One matrix size -/

section Det
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ} {z : ℂ} {F : Matrix (Idx p n) (Idx p n) ℂ}

theorem energy_single (a : Idx p n) : vectorEnergy (Pi.single a (1 : ℂ) : Idx p n → ℂ) ≤ 1 := by
  unfold vectorEnergy
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
  simp

theorem norm_one_le : ‖(1 : Matrix (Idx p n) (Idx p n) ℂ)‖ ≤ 1 := by
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => by simp

/-- The normalized tested trace of `Υ°` equals
`n⁻¹ (Tr F - Tr(F L₀ J) + Tr(F Γ[J] J))`. -/
theorem Tcal_J_only (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) :
    Tcal B A z F Z = ninv n * (Matrix.trace F - Matrix.trace (F * L0 B A z * Jmat B A z Z) +
      Matrix.trace (F * Gam (Jmat B A z Z) * Jmat B A z Z)) := by
  rw [Tcal, Upso, X_mul_J hB hA hz]
  simp only [mul_add, mul_sub, mul_one, Matrix.trace_add, Matrix.trace_sub, mul_assoc]

/-- The trace against a fixed matrix, as a bounded real-linear map. -/
noncomputable def trCLM (G : Matrix (Idx p n) (Idx p n) ℂ) :
    Matrix (Idx p n) (Idx p n) ℂ →L[ℝ] ℂ :=
  (Matrix.traceLinearMap (Idx p n) ℝ ℂ).toContinuousLinearMap.comp
    (ContinuousLinearMap.mul ℝ (Matrix (Idx p n) (Idx p n) ℂ) G)

theorem trCLM_apply (G M : Matrix (Idx p n) (Idx p n) ℂ) : trCLM G M = Matrix.trace (G * M) := rfl

theorem trCLM_le {G : Matrix (Idx p n) (Idx p n) ℂ} (hG : ‖G‖ ≤ 1) (M : Matrix (Idx p n) (Idx p n) ℂ) :
    ‖trCLM G M‖ ≤ Fintype.card (Idx p n) * ‖M‖ := by
  rw [trCLM_apply]
  refine (norm_trace_le _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  exact (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul_of_nonneg_right hG (norm_nonneg _)).trans
    (one_mul _).le)

variable {b j : ℝ} {μ : n} {i : p}

/-- `y_{μi}` along the entry `(μ, i)`. -/
theorem growth_yline (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) (hb1 : 1 ≤ b)
    (hb : beta2 (Jmat B A z Z) μ i ≤ b) (hj1 : 1 ≤ j) (hj : ‖Jmat B A z Z‖ ≤ j) (hF : ‖F‖ ≤ 1) :
    Growth (fun t => ycoef B A z F (replaceRealEntry Z μ i t) μ i) (Z μ i) b
      (Fintype.card (Idx p n) * j ^ 2) cJ := by
  have hJ := growth_J hB hA hz Z μ i hb1 hb hj1 hj
  have hFD : ‖F * Dmat μ i‖ ≤ 1 := (Matrix.l2_opNorm_mul _ _).trans
    ((mul_le_mul hF (norm_Dmat_le μ i) (norm_nonneg _) zero_le_one).trans (one_mul 1).le)
  exact hJ.clm (trCLM (F * Dmat μ i)) (trCLM_le hFD) (Nat.cast_nonneg _)

/-- The constants of `𝒯`. -/
def cT : ℕ → ℝ := fun k => (1 + cmul (fun _ => 1) cJ k) + cmul (cmul (fun _ => 1) cJ) cJ k

theorem cT_nonneg (k : ℕ) : 0 ≤ cT k := by
  have h1 : ∀ _k : ℕ, (0 : ℝ) ≤ 1 := fun _ => zero_le_one
  unfold cT
  have := cmul_nonneg h1 cJ_nonneg k
  have := cmul_nonneg (cmul_nonneg h1 cJ_nonneg) cJ_nonneg k
  linarith

/-- `𝒯` along the entry `(μ, i)`; `q` bounds `|p|`, `‖L₀‖` and `1`. -/
theorem growth_Tline (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) (hb1 : 1 ≤ b)
    (hb : beta2 (Jmat B A z Z) μ i ≤ b) (hj1 : 1 ≤ j) (hj : ‖Jmat B A z Z‖ ≤ j) (hF : ‖F‖ ≤ 1)
    {q : ℝ} (hq1 : 1 ≤ q) (hqp : (Fintype.card p : ℝ) ≤ q)
    (hqL : ‖(L0 B A z : Matrix (Idx p n) (Idx p n) ℂ)‖ ≤ q) :
    Growth (fun t => Tcal B A z F (replaceRealEntry Z μ i t)) (Z μ i) b
      ((Fintype.card n : ℝ)⁻¹ * Fintype.card (Idx p n) * (j ^ 4 * q)) cT := by
  have hJ := growth_J hB hA hz Z μ i hb1 hb hj1 hj
  have hb0 : 0 ≤ b := by linarith
  have hj0 : 0 ≤ j := by linarith
  have hq0 : 0 ≤ q := by linarith
  have h1c : ∀ _k : ℕ, (0 : ℝ) ≤ 1 := fun _ => zero_le_one
  have hFL : ‖F * L0 B A z‖ ≤ q := (Matrix.l2_opNorm_mul _ _).trans
    ((mul_le_mul hF hqL (norm_nonneg _) zero_le_one).trans (one_mul q).le)
  have hGam : Growth (fun t => Gam (Jmat B A z (replaceRealEntry Z μ i t))) (Z μ i) b
      (Fintype.card p * j ^ 2) cJ :=
    hJ.clm GamL (fun v => norm_Gam_le v) (Nat.cast_nonneg _)
  have hN : 0 ≤ j ^ 4 * q := by positivity
  have h1N : (1 : ℝ) ≤ j ^ 4 * q := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hj1) hq1
  have u1 : Growth (fun _ => F) (Z μ i) b (j ^ 4 * q) fun _ => 1 :=
    Growth.const F hb1 (hF.trans h1N)
  have u2 := (((Growth.const (t := Z μ i) (F * L0 B A z) hb1 hFL).mul hJ).neg).mono hb0
    (cmul_nonneg h1c cJ_nonneg) (by
      calc q * j ^ 2 ≤ q * j ^ 4 := mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hj1 (by norm_num)) hq0
        _ = _ := by ring) (fun _ => le_rfl) hN
  have u3 := (((Growth.const (t := Z μ i) F hb1 hF).mul hGam).mul hJ).mono hb0
    (cmul_nonneg (cmul_nonneg h1c cJ_nonneg) cJ_nonneg) (by
      calc 1 * (Fintype.card p * j ^ 2) * j ^ 2 = j ^ 4 * Fintype.card p := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hqp (by positivity)) (fun _ => le_rfl) hN
  have h := ((u1.add u2).add u3).clm ((ContinuousLinearMap.mul ℝ ℂ (ninv n)).comp (trCLM 1))
    (R := (Fintype.card n : ℝ)⁻¹ * Fintype.card (Idx p n)) (fun v => by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', norm_mul, ninv_norm,
        mul_assoc]
      exact mul_le_mul_of_nonneg_left (trCLM_le norm_one_le v) (by positivity)) (by positivity)
  have e : (fun t => Tcal B A z F (replaceRealEntry Z μ i t)) = fun t =>
      ((ContinuousLinearMap.mul ℝ ℂ (ninv n)).comp (trCLM 1))
        (F + -(F * L0 B A z * Jmat B A z (replaceRealEntry Z μ i t)) +
          F * Gam (Jmat B A z (replaceRealEntry Z μ i t)) * Jmat B A z (replaceRealEntry Z μ i t)) := by
    funext t
    rw [Tcal_J_only hB hA hz, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
      trCLM_apply, one_mul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_neg, sub_eq_add_neg]
  rw [e]
  exact h

theorem y_contDiff_matrix (F : Matrix (Idx p n) (Idx p n) ℂ) (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (c : ℂ) (μ : n) (i : p) :
    ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞)) fun M : Matrix n p ℝ => c * ycoef B A z F M μ i := by
  have hJ := J_contDiff_matrix (n := n) (p := p) hB hA hz
  exact contDiff_const.mul ((trCLM (F * Dmat μ i)).contDiff.comp hJ)

theorem T_contDiff_matrix (F : Matrix (Idx p n) (Idx p n) ℂ) (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) :
    ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞)) fun M : Matrix n p ℝ => Tcal B A z F M := by
  have hJ := J_contDiff_matrix (n := n) (p := p) hB hA hz
  have hG := (GamL (p := p) (n := n)).contDiff.comp hJ
  have h := (contDiff_const (c := ninv n)).mul (((contDiff_const (c := Matrix.trace F)).sub
    ((trCLM (F * L0 B A z)).contDiff.comp hJ)).add
    ((trCLM 1).contDiff.comp (((contDiff_const (c := F)).mul hG).mul hJ)))
  have e : (fun M : Matrix n p ℝ => Tcal B A z F M) = fun M => ninv n *
      (Matrix.trace F - (trCLM (F * L0 B A z) ∘ Jmat B A z) M +
        (trCLM 1 ∘ fun M => F * (GamL ∘ Jmat B A z) M * Jmat B A z M) M) := by
    funext M
    simp only [Function.comp_apply, trCLM_apply, one_mul, GamL_apply]
    exact Tcal_J_only hB hA hz M
  rw [e]
  exact h

end Det

/-! ### The random matrix -/

section Fam
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {U : ℕ → Type*} {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {z : ∀ n, U n → ℂ} {PiD : ∀ n, U n → Matrix (Ix p n) (Ix p n) ℂ}
  {im_m φ : ∀ n, U n → ℝ} {K : ℝ} {χ : ℕ → ℝ} {C4 cχ KL : ℝ}

/-- The index of the averaged bound: the spectral parameter and `F` with `‖F‖ ≤ 1`. -/
abbrev Wx (U : ℕ → Type*) (p : ℕ → ℕ) (n : ℕ) := U n × MBall p n

section Defs
variable (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ) (A : ∀ n, Matrix (Fin n) (Fin n) ℝ)
  (z : ∀ n, U n → ℂ)

/-- `n⁻¹ y_{μi}` as a function of the matrix. -/
noncomputable def HAT (n : ℕ) (w : Wx U p n) (s : Sx p n) (M : Matrix (Fin n) (Fin (p n)) ℝ) : ℂ :=
  ninv (Fin n) * ycoef (B n) (A n) (z n w.1) w.2.1 M s.1 s.2

/-- `𝒯` as a function of the matrix. -/
noncomputable def HYT (n : ℕ) (w : Wx U p n) (M : Matrix (Fin n) (Fin (p n)) ℝ) : ℂ :=
  Tcal (B n) (A n) (z n w.1) w.2.1 M

noncomputable def HET (e n : ℕ) (w : Wx U p n) (s : Sx p n) (M : Matrix (Fin n) (Fin (p n)) ℝ) :
    ℂ :=
  HAT B A z n w s M * Wpow e (HYT B A z n w M)

variable (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ)

/-- `n⁻¹ y_{μi}` along the entry. -/
noncomputable def aT (n : ℕ) (w : Wx U p n) (s : Sx p n) (ω : Ω n) (r : ℝ) : ℂ :=
  HAT B A z n w s (replaceRealEntry (Z n ω) s.1 s.2 r)

/-- `𝒯` along the entry. -/
noncomputable def yT (n : ℕ) (w : Wx U p n) (s : Sx p n) (ω : Ω n) (r : ℝ) : ℂ :=
  HYT B A z n w (replaceRealEntry (Z n ω) s.1 s.2 r)

/-- `𝒯 = n⁻¹ Tr(F Υ°)`. -/
noncomputable def Tv (n : ℕ) (w : Wx U p n) (ω : Ω n) : ℂ := HYT B A z n w (Z n ω)

/-- `n⁻¹ Tr(F Γ[J] J)`. -/
noncomputable def GT (n : ℕ) (w : Wx U p n) (ω : Ω n) : ℂ :=
  ninv (Fin n) * Matrix.trace (w.2.1 * Gam (Jmat (B n) (A n) (z n w.1) (Z n ω)) *
    Jmat (B n) (A n) (z n w.1) (Z n ω))

end Defs

omit [∀ n, MeasurableSpace (Ω n)] in
/-- The averaged fluctuation equals the sum of entries times normalized
trace coefficients, plus the normalized tested covariance trace. -/
theorem T_decomp (n : ℕ) (w : Wx U p n) (ω : Ω n) :
    Tv B A z Z n w ω = ∑ s : Sx p n, (Z n ω s.1 s.2 : ℂ) * aT B A z Z n w s ω (Z n ω s.1 s.2) +
      GT B A z Z n w ω := by
  unfold Tv HYT GT aT HAT
  rw [T_expansion, Fintype.sum_prod_type, mul_sum]
  congr 1
  refine sum_congr rfl fun μ _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [replaceRealEntry_original]
  ring

/-- The normalized sum of coefficient derivatives at the current entry
values equals the negative normalized tested covariance trace. -/
theorem T_cancel (S : Standing μ p B A Z z PiD im_m φ K) (n : ℕ) (w : Wx U p n) (ω : Ω n) :
    ∑ s : Sx p n, (((n : ℝ)⁻¹ : ℝ) : ℂ) * deriv (aT B A z Z n w s ω) (Z n ω s.1 s.2) =
      -GT B A z Z n w ω := by
  have hB := S.symm_B n
  have hA := S.symm_A n
  have hz := S.im_z n w.1
  have hb := cancellation_b (F := w.2.1) hB hA hz (Z n ω)
  have hn : (((n : ℝ)⁻¹ : ℝ) : ℂ) = ninv (Fin n) := by rw [ninv, Fintype.card_fin]; push_cast; rfl
  have hd : ∀ s : Sx p n, deriv (aT B A z Z n w s ω) (Z n ω s.1 s.2) = ninv (Fin n) *
      deriv (fun t => ycoef (B n) (A n) (z n w.1) w.2.1 (replaceRealEntry (Z n ω) s.1 s.2 t)
        s.1 s.2) (Z n ω s.1 s.2) := by
    intro s
    have hf : Differentiable ℝ (fun t => ycoef (B n) (A n) (z n w.1) w.2.1
        (replaceRealEntry (Z n ω) s.1 s.2 t) s.1 s.2) :=
      (line_contDiff ((trCLM (w.2.1 * Dmat s.1 s.2)).contDiff.comp
        (J_contDiff_matrix hB hA hz)) (Z n ω) s.1 s.2 1).differentiable (by simp)
    exact deriv_const_mul _ (hf _)
  simp only [hd, hn]
  rw [← mul_sum, ← mul_sum]
  simp only [Fintype.sum_prod_type]
  rw [hb, GT, mul_neg]

omit [∀ n, MeasurableSpace (Ω n)] in
theorem T_at_entry (n : ℕ) (w : Wx U p n) (s : Sx p n) (ω : Ω n) :
    yT B A z Z n w s ω (Z n ω s.1 s.2) = Tv B A z Z n w ω := by
  simp only [yT, Tv, replaceRealEntry_original]

theorem HAT_contDiff (S : Standing μ p B A Z z PiD im_m φ K) (n : ℕ) (w : Wx U p n) (s : Sx p n) :
    ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞)) (HAT B A z n w s) :=
  y_contDiff_matrix w.2.1 (S.symm_B n) (S.symm_A n) (S.im_z n w.1) _ s.1 s.2

theorem HYT_contDiff (S : Standing μ p B A Z z PiD im_m φ K) (n : ℕ) (w : Wx U p n) :
    ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞)) (HYT B A z n w) :=
  T_contDiff_matrix w.2.1 (S.symm_B n) (S.symm_A n) (S.im_z n w.1)

theorem HET_contDiff (S : Standing μ p B A Z z PiD im_m φ K) (e n : ℕ) (w : Wx U p n)
    (s : Sx p n) : ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞)) (HET B A z e n w s) :=
  Wpow_contDiff_matrix (HAT_contDiff S n w s) (HYT_contDiff S n w) e

/-! ### Growth under entry replacement -/

/-- The coefficient and averaged fluctuation have entry-replacement
growth with exponents `14` and `28`; their moment product has exponent `14 + 28(2e - 1)`. -/
theorem QAss.growth_T (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) :
    FamGrowth B A (fun n (w : Wx U p n) => z n w.1) (HAT B A z) cJ 14 ∧
    FamGrowth B A (fun n (w : Wx U p n) => z n w.1) (fun n w _ => HYT B A z n w) cT 28 ∧
    ∀ e : ℕ, 1 ≤ e → FamGrowth B A (fun n (w : Wx U p n) => z n w.1) (HET B A z e)
      (cWp cJ cT e) (14 + 28 * (2 * e - 1)) := by
  have S := H.std
  have hK := S.one_le
  have key : ∀ᶠ n : ℕ in atTop, ∀ (w : Wx U p n) (s : Sx p n) (M : Matrix (Fin n) (Fin (p n)) ℝ),
      (∀ a b, |M a b| ≤ 1) → ∀ b : ℝ, 1 ≤ b →
      beta2 (Jmat (B n) (A n) (z n w.1) M) s.1 s.2 ≤ b →
      Growth (fun r => HAT B A z n w s (replaceRealEntry M s.1 s.2 r)) (M s.1 s.2) b
        ((n : ℝ) ^ 14) cJ ∧
      Growth (fun r => HYT B A z n w (replaceRealEntry M s.1 s.2 r)) (M s.1 s.2) b
        ((n : ℝ) ^ 28) cT := by
    filter_upwards [H.norm_J, eventually_ge_atTop (Nat.ceil (max (K + 2) KL)),
      eventually_one_le_natCast] with n hJ hcn hn w s M hM b hb1 hb
    have hcn' : max (K + 2) KL ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hcn)
    have hK2 : K + 2 ≤ n := (le_max_left _ _).trans hcn'
    have hn0 : (0 : ℝ) < n := lt_of_lt_of_le one_pos hn
    have hj1 : (1 : ℝ) ≤ (n : ℝ) ^ 6 := one_le_pow₀ hn
    have hinv : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn
    have hI : (Fintype.card (Ix p n) : ℝ) ≤ (n : ℝ) ^ 2 := by
      have e : (Fintype.card (Ix p n) : ℝ) = p n + (n + n) := by
        simp [Fintype.card_sum]
      rw [e]
      have := S.aspect n
      nlinarith
    constructor
    · have h := (growth_yline (F := w.2.1) (S.symm_B n) (S.symm_A n) (S.im_z n w.1) M hb1 hb hj1
        (hJ w.1 M hM) w.2.2).clm (ContinuousLinearMap.mul ℝ ℂ (ninv (Fin n))) (R := 1) (fun v => by
          rw [ContinuousLinearMap.mul_apply', norm_mul, ninv_norm, Fintype.card_fin]
          exact mul_le_mul_of_nonneg_right hinv (norm_nonneg _)) zero_le_one
      refine h.mono (by linarith) cJ_nonneg ?_ (fun _ => le_rfl) (by positivity)
      calc (1 : ℝ) * (Fintype.card (Ix p n) * ((n : ℝ) ^ 6) ^ 2) ≤ (n : ℝ) ^ 2 * ((n : ℝ) ^ 6) ^ 2 := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_right hI (by positivity)
        _ = _ := by ring
    · have hq1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn
      have h := growth_Tline (F := w.2.1) (S.symm_B n) (S.symm_A n) (S.im_z n w.1) M hb1 hb hj1
        (hJ w.1 M hM) w.2.2 hq1
        (by
          rw [Fintype.card_fin, sq]
          exact (S.aspect n).trans (mul_le_mul_of_nonneg_right (by linarith) hn0.le))
        ((H.norm_L0 n w.1).trans (((le_max_right _ _).trans hcn').trans (le_self_pow₀ hn two_ne_zero)))
      refine h.mono (by linarith) cT_nonneg ?_ (fun _ => le_rfl) (by positivity)
      rw [Fintype.card_fin]
      calc (n : ℝ)⁻¹ * Fintype.card (Ix p n) * (((n : ℝ) ^ 6) ^ 4 * (n : ℝ) ^ 2) ≤
            1 * (n : ℝ) ^ 2 * (((n : ℝ) ^ 6) ^ 4 * (n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hinv hI (Nat.cast_nonneg _) zero_le_one)
              (by positivity)
        _ = _ := by ring
  refine ⟨?_, ?_, fun e he => ?_⟩
  · filter_upwards [key] with n h w s M hM b hb1 hb using (h w s M hM b hb1 hb).1
  · filter_upwards [key] with n h w s M hM b hb1 hb using (h w s M hM b hb1 hb).2
  · filter_upwards [key] with n h w s M hM b hb1 hb
    have g := (h w s M hM b hb1 hb).1.Wpow' (h w s M hM b hb1 hb).2 hb1 he
    have e1 : (n : ℝ) ^ 14 * ((n : ℝ) ^ 28) ^ (2 * e - 1) = (n : ℝ) ^ (14 + 28 * (2 * e - 1)) := by
      rw [pow_add, pow_mul]
    rw [e1] at g
    exact g

variable [∀ n, IsProbabilityMeasure (μ n)]

/-- The environment of the remainder for the index `(u, F)`. -/
theorem QAss.lineEnvW (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) :
    LineEnv μ p B A Z (fun n (w : Wx U p n) => z n w.1) (fun n w => 1 + φ n w.1) χ C4 cχ where
  ent := H.ent
  symm_B := H.std.symm_B
  symm_A := H.std.symm_A
  im_z n w := H.std.im_z n w.1
  one_le_w n w := by linarith [H.std.phi_nonneg n w.1]
  small := by filter_upwards [H.small] with n h w using h w.1
  beta := H.beta2_dom.comap (V := fun n => Wx U p n × Sx p n) fun n u => (u.1.1, u.2)
  card := card_sites H.std
  norm_J := by filter_upwards [H.norm_J] with n h w M hM using h w.1 M hM

end Fam

end AnisotropicLocalLaws
