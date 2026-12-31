import AnisotropicLocalLaws.Fluctuation.MomentTerms
import AnisotropicLocalLaws.Truncation.BoundedLaw

/-! # Terms in the anisotropic moment expansion

`anFirst`, `anX`, and `anR` define the initial, cumulant, and remainder terms.
`QAss.stepData2U` supplies the signed moment-recursion data for these quantities.
The term bounds control the first-cumulant cancellation, higher cumulants, and remainders.
The final construction obtains these assumptions from deterministic model data and entry bounds.
-/

open MeasureTheory Filter Finset ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

/-! ### The terms of the expansion -/

section Defs
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
  {U : ℕ → Type*} {p : ℕ → ℕ} (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
  (A : ∀ n, Matrix (Fin n) (Fin n) ℝ) (z : ∀ n, U n → ℂ)
  (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ)

/-- The expectation of `(Γ[J] J)_{xy}` times
`(Υ°_{xy})^(e - 1) conj(Υ°_{xy})^e` at the selected spectral and vector labels. -/
noncomputable def anFirst (e n : ℕ) (v : Ux U p n) : ℂ :=
  ∫ ω, GU B A z Z n v ω * Wpow e (Uv B A z Z n v ω) ∂(μ n)

/-- The sum over sites of the expected derivative of order `k` of
`w (Υ°)^(e - 1) conj(Υ°)^e`, weighted by the entry cumulant of order `k + 1` over `k!`. -/
noncomputable def anX (e k n : ℕ) (v : Ux U p n) : ℂ :=
  ∑ s : Sx p n, ((kpZ μ Z k n s / k.factorial : ℝ) : ℂ) *
    ∫ ω, iteratedDeriv k (fun t => aU B A z Z n v s ω t * Wpow e (yU B A z Z n v s ω t))
      (Z n ω s.1 s.2) ∂(μ n)

/-- The expected entry times `w (Υ°)^(e - 1) conj(Υ°)^e` minus
the cumulant terms of orders one through `l` at the specified site. -/
noncomputable def anR (e l n : ℕ) (v : Ux U p n) (s : Sx p n) : ℂ :=
  (∫ ω, (Z n ω s.1 s.2 : ℂ) *
      (aU B A z Z n v s ω (Z n ω s.1 s.2) * Wpow e (Uv B A z Z n v ω)) ∂(μ n)) -
    ∑ k ∈ Icc 1 l, ((kpZ μ Z k n s / k.factorial : ℝ) : ℂ) *
      ∫ ω, iteratedDeriv k (fun t => aU B A z Z n v s ω t * Wpow e (yU B A z Z n v s ω t))
        (Z n ω s.1 s.2) ∂(μ n)

end Defs

/-! ### The expansion order -/

/-- An expansion order that depends only on the decay exponent `D`, the support exponent `c` and
the moment index `e`. The number `12 + 26 (2e - 1)` is the growth exponent of the moment product. -/
noncomputable def cumulantOrder (D c : ℝ) (e : ℕ) : ℕ :=
  ⌊4 * (((12 + 26 * (2 * e - 1) : ℕ) : ℝ) + D + 4) / c + 1⌋₊ + 1

theorem one_le_cumulantOrder (D c : ℝ) (e : ℕ) : 1 ≤ cumulantOrder D c e := Nat.le_add_left _ _

/-- For `D > 0`, the order is nonincreasing in the support exponent `c > 0`. -/
theorem cumulantOrder_anti {D c c' : ℝ} (hD : 0 < D) (hc : 0 < c) (h : c ≤ c') (e : ℕ) :
    cumulantOrder D c' e ≤ cumulantOrder D c e := by
  unfold cumulantOrder
  gcongr

theorem lt_of_cumulantOrder_le {D c : ℝ} {e l : ℕ} (h : cumulantOrder D c e ≤ l) :
    4 * (((12 + 26 * (2 * e - 1) : ℕ) : ℝ) + D + 4) / c + 1 < l :=
  (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast h)

/-! ### Under the standing assumptions of the moment argument -/

section QA
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {U : ℕ → Type*} {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {z : ∀ n, U n → ℂ} {PiD : ∀ n, U n → Matrix (Ix p n) (Ix p n) ℂ}
  {im_m φ : ∀ n, U n → ℝ} {K : ℝ} {χ : ℕ → ℝ} {C4 cχ KL : ℝ}

/-- The anisotropic coefficient, fluctuation, covariance term, and actual
entry cumulants satisfy the signed moment-recursion assumptions with scale `PhiT`. -/
theorem QAss.stepData2U (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) :
    StepData2 μ (aU B A z Z) (yU B A z Z) (fun n s ω => Z n ω s.1 s.2) (Uv B A z Z)
      (GU B A z Z) (kpZ μ Z) (cZ χ) (fun n v => PhiT z im_m φ χ n v.1) := by
  have S := H.std
  have E := H.ent
  have hX := E.cumExp
  have L := H.lineEnvU
  obtain ⟨-, -, gE⟩ := H.growth_U
  have mY0 : ∀ n (v : Ux U p n), AEStronglyMeasurable (Uv B A z Z n v) (μ n) := fun n v =>
    (measurable_of_matrix (E.meas n) (HYU_contDiff S n v).continuous).aestronglyMeasurable
  exact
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

/-- For `e ≥ 1`, the norm of the initial term plus `X₁` (using `κ₂`)
is deterministically dominated by `PhiT²` times the normalized even moment
to the power `2e - 2`, uniformly in the spectral and vector labels. -/
theorem QAss.aniso_terms_i (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) {e : ℕ} (he : 1 ≤ e) :
    DDom (fun n (v : Ux U p n) => ‖anFirst μ B A z Z e n v + anX μ B A z Z e 1 n v‖)
      (fun n v => PhiT z im_m φ χ n v.1 ^ 2 *
        momNorm (μ n) (Uv B A z Z n v) e ^ (2 * e - 2)) :=
  H.stepData2U.terms_i he

/-- For `e ≥ 1` and fixed `k ≥ 2`, the higher-cumulant term is
deterministically dominated by the displayed sum of powers of `PhiT`
and normalized even moments. -/
theorem QAss.aniso_terms_ii (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) {e : ℕ} (he : 1 ≤ e)
    {k : ℕ} (hk : 2 ≤ k) :
    DDom (fun n (v : Ux U p n) => ‖anX μ B A z Z e k n v‖)
      (fun n v => ∑ j ∈ Icc 1 (2 * e),
        PhiT z im_m φ χ n v.1 ^ j * momNorm (μ n) (Uv B A z Z n v) e ^ (2 * e - j)) :=
  H.stepData2U.terms_ii he hk

/-- For every positive decay exponent `D`, every `e ≥ 1` and every order `l` at least
`cumulantOrder D cχ e`, the sum of the remainder norms, and each of them, is at most `n^{-D}`
for large `n`, uniformly in the labels. The order depends only on `D`, `cχ` and `e`. -/
theorem QAss.aniso_terms_iii (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) {e : ℕ} (he : 1 ≤ e)
    {D : ℝ} (hD : 0 < D) {l : ℕ} (hl : cumulantOrder D cχ e ≤ l) :
    ∀ᶠ n : ℕ in atTop, ∀ v : Ux U p n,
      (∑ s, ‖anR μ B A z Z e l n v s‖ ≤ (n : ℝ) ^ (-D)) ∧
        ∀ s, ‖anR μ B A z Z e l n v s‖ ≤ (n : ℝ) ^ (-D) := by
  obtain ⟨-, -, gE⟩ := H.growth_U
  have h := H.lineEnvU.remainder_of_lt H.ent.cumExp (gE e he)
    (cWp_nonneg cJ_nonneg cU_nonneg e) (fun n v s => HEU_contDiff H.std e n v s) hD
    (lt_of_cumulantOrder_le hl)
  filter_upwards [h] with n hn v
  have h1 : ∑ s, ‖anR μ B A z Z e l n v s‖ ≤ (n : ℝ) ^ (-D) := by
    refine (le_of_eq (sum_congr rfl fun s _ => ?_)).trans (hn v)
    simp only [anR, aU, yU, Uv, HEU, HYU, replaceRealEntry_original]
  exact ⟨h1, fun s => (single_le_sum (f := fun s => ‖anR μ B A z Z e l n v s‖)
    (fun _ _ => norm_nonneg _) (mem_univ s)).trans h1⟩

end QA

/-! ### Constructing the moment assumptions -/

section Entr
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {U : ℕ → Type*} {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {z : ∀ n, U n → ℂ} {φ : ∀ n, U n → ℝ} {K : ℝ} {χ : ℕ → ℝ} {C4 cχ τ δ₀ : ℝ}

/-- Deterministic model data, truncated entries, the spectral-height bound,
and a small polynomial comparison scale for `J - Π` give `QAss`
with the displayed constants and support-decay exponent. -/
theorem ModelDet.qAss (D : ModelDet p B A z K) (E : Entries μ p Z χ C4 cχ)
    (hχ : ∀ᶠ n : ℕ in atTop, χ n ≤ (n : ℝ) ^ (-cχ))
    (hη : ∀ (n : ℕ) u, (n : ℝ) ^ (-1 + τ) ≤ (z n u).im) (hδ : 0 < δ₀) (hδτ : δ₀ < τ)
    (hδc : 2 * δ₀ < cχ) (hφ0 : ∀ n u, 0 ≤ φ n u) (hφ : ∀ (n : ℕ) u, φ n u ≤ (n : ℝ) ^ δ₀)
    (hJ : ODomMat μ (fun n u ω => Jmat (B n) (A n) (z n u) (Z n ω) -
      Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u))) (fun n u _ => φ n u)) :
    QAss μ p B A Z z (fun n u => Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u)))
      (fun n u => (mdet (B n) (A n) (z n u)).im) φ (40 * (K + 5) ^ 11) χ C4 (cχ - 2 * δ₀)
      (4 * (K + 5)) := by
  have hη1 : ∀ (n : ℕ) u, (n : ℝ)⁻¹ ≤ (z n u).im := fun n u => by
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast D.pos n u
    refine le_trans ?_ (hη n u)
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  have M := (D.model_of_entries E hχ hη1).withPhi hφ0 hJ
  refine
    { std := M.standing
      ent := E.withExp (by linarith)
      one_le_KL := by linarith [M.one_le]
      norm_L0 := M.norm_L0
      rho_le := ?_
      small := ?_
      eta := Eventually.of_forall hη1 }
  · refine rho2_le_one_of_pow z _ φ hδ.le hδτ (sq_nonneg K) (Eventually.of_forall hη)
      (fun n u => ?_) (Eventually.of_forall hφ)
    exact ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans (D.norm_m n u)
  · filter_upwards [hχ, eventually_le_rpow 2 hδ, eventually_one_le_natCast] with n h1 h2 hn u
    have h0 : (0 : ℝ) < n := by linarith
    have h3 : (1 : ℝ) ≤ (n : ℝ) ^ δ₀ := Real.one_le_rpow hn hδ.le
    have hcp : 0 < (n : ℝ) ^ (-cχ) := Real.rpow_pos_of_pos h0 _
    have hφn := hφ n u
    have hφ0n := hφ0 n u
    calc (1 + φ n u) * χ n ≤ (1 + (n : ℝ) ^ δ₀) * (n : ℝ) ^ (-cχ) :=
          mul_le_mul (by linarith) h1 (E.χ_nonneg n) (by linarith)
      _ ≤ ((n : ℝ) ^ δ₀ * (n : ℝ) ^ δ₀) * (n : ℝ) ^ (-cχ) :=
          mul_le_mul_of_nonneg_right (by nlinarith) hcp.le
      _ = (n : ℝ) ^ (-(cχ - 2 * δ₀)) := by
          rw [← Real.rpow_add h0, ← Real.rpow_add h0]; congr 1; ring

end Entr



end AnisotropicLocalLaws
