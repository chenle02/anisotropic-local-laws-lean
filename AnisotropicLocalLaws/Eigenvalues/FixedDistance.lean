import AnisotropicLocalLaws.Eigenvalues.Exclusion
import AnisotropicLocalLaws.Truncation.AveragedLaw

/-! # Eigenvalues at fixed distance from the support

`compErr` defines the averaged comparison error.
`im_mn_small` bounds the empirical imaginary part on an exterior horizontal line
from comparison, a Stieltjes representation and truncation estimates.
`fixed_distance` excludes eigenvalues at a fixed distance from the limiting support.
-/

open MeasureTheory Filter Finset
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

/-! ### The Stieltjes transform away from the support -/

section Transform
variable {F : Measure ℝ} [IsProbabilityMeasure F]

omit [IsProbabilityMeasure F] in
theorem ae_far {E d : ℝ} (hE : d ≤ Metric.infDist E F.support) : ∀ᵐ t ∂F, d ≤ |t - E| := by
  filter_upwards [Measure.support_mem_ae (μ := F)] with t ht
  have := Metric.infDist_le_dist_of_mem (x := E) ht
  rw [Real.dist_eq, abs_sub_comm] at this
  exact hE.trans this

/-- `|∫ (t - z)⁻¹ F(dt)| ≤ 1/d` if `Re z` is at distance at least `d` from `supp F`. -/
theorem norm_transform_le {z : ℂ} {d : ℝ} (hd : 0 < d) (hE : d ≤ Metric.infDist z.re F.support) :
    ‖∫ t, ((t : ℂ) - z)⁻¹ ∂F‖ ≤ d⁻¹ := by
  have h : ∀ᵐ t : ℝ ∂F, ‖((t : ℂ) - z)⁻¹‖ ≤ d⁻¹ := by
    filter_upwards [ae_far hE] with t ht
    rw [norm_inv]
    refine inv_anti₀ hd (ht.trans ?_)
    have := Complex.abs_re_le_norm ((t : ℂ) - z)
    simpa using this
  simpa using norm_integral_le_of_norm_le_const h

/-- `0 ≤ Im ∫ (t - z)⁻¹ F(dt) ≤ η/d²` if `Re z` is at distance at least `d` from `supp F`. -/
theorem im_transform_le {z : ℂ} {d : ℝ} (hd : 0 < d) (hz : 0 < z.im)
    (hE : d ≤ Metric.infDist z.re F.support) :
    0 ≤ (∫ t, ((t : ℂ) - z)⁻¹ ∂F).im ∧ (∫ t, ((t : ℂ) - z)⁻¹ ∂F).im ≤ z.im / d ^ 2 := by
  have hne : ∀ t : ℝ, (t : ℂ) - z ≠ 0 := fun t h0 => by
    have := congrArg Complex.im h0
    simp at this
    exact hz.ne' this
  have hcont : Continuous fun t : ℝ => ((t : ℂ) - z)⁻¹ :=
    (Complex.continuous_ofReal.sub continuous_const).inv₀ hne
  have hint : Integrable (fun t : ℝ => ((t : ℂ) - z)⁻¹) F := by
    refine Integrable.of_bound hcont.aestronglyMeasurable d⁻¹ ?_
    filter_upwards [ae_far hE] with t ht
    rw [norm_inv]
    refine inv_anti₀ hd (ht.trans ?_)
    simpa using Complex.abs_re_le_norm ((t : ℂ) - z)
  have e : (∫ t, ((t : ℂ) - z)⁻¹ ∂F).im = ∫ t, (((t : ℂ) - z)⁻¹).im ∂F :=
    (integral_im hint).symm
  have e2 : ∀ t : ℝ, (((t : ℂ) - z)⁻¹).im = z.im / Complex.normSq ((t : ℂ) - z) := by
    intro t; rw [Complex.inv_im]; simp
  rw [e]
  constructor
  · refine integral_nonneg fun t => ?_
    simp only [Pi.zero_apply, e2]
    exact div_nonneg hz.le (Complex.normSq_nonneg _)
  · have h : ∀ᵐ t : ℝ ∂F, (((t : ℂ) - z)⁻¹).im ≤ z.im / d ^ 2 := by
      filter_upwards [ae_far hE] with t ht
      rw [e2]
      refine div_le_div_of_nonneg_left hz.le (by positivity) ?_
      have h1 : d ^ 2 ≤ (t - z.re) ^ 2 := by
        rw [← sq_abs (t - z.re)]; exact pow_le_pow_left₀ hd.le ht 2
      rw [Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.ofReal_re]
      nlinarith [mul_self_nonneg ((t : ℂ) - z).im]
    calc ∫ t, (((t : ℂ) - z)⁻¹).im ∂F ≤ ∫ _t, z.im / d ^ 2 ∂F :=
          integral_mono_ae hint.im (integrable_const _) h
      _ = z.im / d ^ 2 := by simp

end Transform

/-! ### Comparison error -/

/-- The error `ϱ_Ψ² + Ψ² + Φ²/(g + Φ)`, with Φ evaluated at `Cm n^{-1/2} + Ψ`. -/
noncomputable def compErr {U : ℕ → Type*} (z : ∀ n, U n → ℂ) (im_m g : ∀ n, U n → ℝ) (Cm : ℝ)
    (n : ℕ) (u : U n) : ℝ :=
  rho2 z im_m (PsiT z im_m) n u + PsiT z im_m n u ^ 2 +
    PhiT z im_m (fun n u => Cm * (n : ℝ) ^ (-(1 / 2 : ℝ)) + PsiT z im_m n u)
        (fun n => Cm * (n : ℝ) ^ (-(1 / 2 : ℝ))) n u ^ 2 /
      (g n u + PhiT z im_m (fun n u => Cm * (n : ℝ) ^ (-(1 / 2 : ℝ)) + PsiT z im_m n u)
        (fun n => Cm * (n : ℝ) ^ (-(1 / 2 : ℝ))) n u)

/-- The constant of `compErr_le`. -/
noncomputable def Kfix (C1 Cm : ℝ) : ℝ :=
  3 * C1 + 4 * C1 ^ 2 + 2 * (1 + (Cm + 2 * C1)) ^ 6 * (Cm ^ 2 + C1 + (Cm + 2 * C1))

theorem Kfix_nonneg {C1 Cm : ℝ} (h1 : 0 ≤ C1) (h2 : 0 ≤ Cm) : 0 ≤ Kfix C1 Cm := by
  unfold Kfix; positivity

/-- With `s = (nη)⁻¹`, `n^{-1/2} ≤ s ≤ 1`, `η ≤ s` and `0 ≤ Im m ≤ C₁η`,
the scaled comparison error with g = 1 is at most `Kfix C₁ Cm * s`. -/
theorem compErr_le {U : ℕ → Type*} {z : ∀ n, U n → ℂ} {im_m : ∀ n, U n → ℝ} {C1 Cm : ℝ}
    (hC1 : 1 ≤ C1) (hCm : 0 ≤ Cm) {n : ℕ} (hn : 1 ≤ n) {u : U n} (hη : 0 < (z n u).im)
    (hs1 : ((n : ℝ) * (z n u).im)⁻¹ ≤ 1) (hηs : (z n u).im ≤ ((n : ℝ) * (z n u).im)⁻¹)
    (hns : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ((n : ℝ) * (z n u).im)⁻¹)
    (hI0 : 0 ≤ im_m n u) (hI : im_m n u ≤ C1 * (z n u).im) :
    (n : ℝ) * (z n u).im * compErr z im_m (fun _ _ => 1) Cm n u ≤
      Kfix C1 Cm * ((n : ℝ) * (z n u).im)⁻¹ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set η := (z n u).im
  set I := im_m n u
  set s := ((n : ℝ) * η)⁻¹ with hs
  set x := (n : ℝ) ^ (-(1 / 2 : ℝ)) with hx
  have hnη : 0 < (n : ℝ) * η := by positivity
  have hs0 : 0 < s := inv_pos.mpr hnη
  have hx0 : 0 ≤ x := Real.rpow_nonneg hn0.le _
  have hxx : x ^ 2 = (n : ℝ)⁻¹ := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num [Real.rpow_neg_one]
  have hIs : I ≤ C1 * s := hI.trans (by gcongr)
  -- `Ψ`
  have hΨ : PsiT z im_m n u = √(I * s) + s := by
    unfold PsiT
    congr 2
    rw [hs]; field_simp
    exact mul_div_cancel_right₀ _ hη.ne'
  set Ψ := PsiT z im_m n u
  have hsq : √(I * s) ≤ C1 * s := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hIs hs0.le,
      mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ C1 - 1) (by linarith : (0 : ℝ) ≤ C1))
        (sq_nonneg s)]
  have hΨ0 : 0 ≤ Ψ := by rw [hΨ]; positivity
  have hΨs : Ψ ≤ 2 * C1 * s := by rw [hΨ]; nlinarith
  have hrho : ∀ φ : ∀ n, U n → ℝ, rho2 z im_m φ n u = (I + φ n u) * s := by
    intro φ
    unfold rho2 nrho
    rw [hs]; field_simp
    exact mul_div_cancel_right₀ _ hη.ne'
  have hnηs : (n : ℝ) * η * s = 1 := mul_inv_cancel₀ hnη.ne'
  -- `Φ`
  set φ : ∀ n, U n → ℝ := fun n u => Cm * (n : ℝ) ^ (-(1 / 2 : ℝ)) + PsiT z im_m n u with hφ
  have hφv : φ n u = Cm * x + Ψ := rfl
  have hφ0 : 0 ≤ φ n u := by rw [hφv]; positivity
  have hφs : φ n u ≤ (Cm + 2 * C1) * s := by
    rw [hφv]; nlinarith [mul_le_mul_of_nonneg_left hns hCm]
  have hφ1 : φ n u ≤ Cm + 2 * C1 :=
    hφs.trans (mul_le_of_le_one_right (by positivity) hs1)
  set Φ := PhiT z im_m φ (fun n => Cm * (n : ℝ) ^ (-(1 / 2 : ℝ))) n u with hΦ
  have hr0 : 0 ≤ (I + φ n u) * s := by positivity
  have hΦv : Φ = (1 + φ n u) ^ 3 * (Cm * x + √((I + φ n u) * s)) := by
    rw [hΦ, PhiT, rr, hrho]
  have hΦ0 : 0 ≤ Φ := by rw [hΦv]; positivity
  have hΦ2 : Φ ^ 2 ≤ (1 + (Cm + 2 * C1)) ^ 6 * (2 * (Cm ^ 2 * (n : ℝ)⁻¹ + (I + φ n u) * s)) := by
    have h1 : (Cm * x + √((I + φ n u) * s)) ^ 2 ≤ 2 * (Cm ^ 2 * (n : ℝ)⁻¹ + (I + φ n u) * s) := by
      have := Real.sq_sqrt hr0
      rw [← hxx]
      nlinarith [sq_nonneg (Cm * x - √((I + φ n u) * s))]
    rw [hΦv, mul_pow, ← pow_mul]
    gcongr
  have hdiv : Φ ^ 2 / (1 + Φ) ≤ Φ ^ 2 := div_le_self (sq_nonneg _) (by linarith)
  -- assembly
  have t1 : (n : ℝ) * η * rho2 z im_m (PsiT z im_m) n u ≤ 3 * C1 * s := by
    rw [hrho]
    calc (n : ℝ) * η * ((I + Ψ) * s) = (I + Ψ) * ((n : ℝ) * η * s) := by ring
      _ = I + Ψ := by rw [hnηs, mul_one]
      _ ≤ 3 * C1 * s := by linarith
  have t2 : (n : ℝ) * η * Ψ ^ 2 ≤ 4 * C1 ^ 2 * s := by
    calc (n : ℝ) * η * Ψ ^ 2 ≤ (n : ℝ) * η * (2 * C1 * s) ^ 2 := by gcongr
      _ = 4 * C1 ^ 2 * s * ((n : ℝ) * η * s) := by ring
      _ = _ := by rw [hnηs, mul_one]
  have t3 : (n : ℝ) * η * (Φ ^ 2 / (1 + Φ)) ≤
      2 * (1 + (Cm + 2 * C1)) ^ 6 * (Cm ^ 2 + C1 + (Cm + 2 * C1)) * s := by
    calc (n : ℝ) * η * (Φ ^ 2 / (1 + Φ))
        ≤ (n : ℝ) * η * ((1 + (Cm + 2 * C1)) ^ 6 *
            (2 * (Cm ^ 2 * (n : ℝ)⁻¹ + (I + φ n u) * s))) := by
          gcongr; exact hdiv.trans hΦ2
      _ = 2 * (1 + (Cm + 2 * C1)) ^ 6 *
            (Cm ^ 2 * η * ((n : ℝ) * (n : ℝ)⁻¹) + (I + φ n u) * ((n : ℝ) * η * s)) := by ring
      _ = 2 * (1 + (Cm + 2 * C1)) ^ 6 * (Cm ^ 2 * η + (I + φ n u)) := by
          rw [hnηs, mul_inv_cancel₀ hn0.ne', mul_one, mul_one]
      _ ≤ 2 * (1 + (Cm + 2 * C1)) ^ 6 *
            (Cm ^ 2 * s + (C1 * s + (Cm + 2 * C1) * s)) := by gcongr
      _ = _ := by ring
  unfold compErr Kfix
  change (n : ℝ) * η * (rho2 z im_m (PsiT z im_m) n u + Ψ ^ 2 + Φ ^ 2 / (1 + Φ)) ≤ _
  rw [mul_add, mul_add]
  linarith

/-! ### The random matrix -/

/-- The exterior domain with `|Re z| ≤ τ⁻¹`, support distance at least τ',
and heights between n^{-1+ε} and τ⁻¹, restricted to positive sizes and heights. -/
def outEps (F : Measure ℝ) (τ τ' ε : ℝ) (n : ℕ) : Set ℂ :=
  {z | 1 ≤ n ∧ |z.re| ≤ τ⁻¹ ∧ τ' ≤ Metric.infDist z.re F.support ∧
    (n : ℝ) ^ (-1 + ε) ≤ z.im ∧ z.im ≤ τ⁻¹}

theorem outEps_im_pos {F : Measure ℝ} {τ τ' ε : ℝ} {n : ℕ} {z : ℂ} (h : z ∈ outEps F τ τ' ε n) :
    0 < z.im :=
  lt_of_lt_of_le (Real.rpow_pos_of_pos (by exact_mod_cast h.1) _) h.2.2.2.1

section Prob
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}

theorem SDom.det_mul_left {U : ℕ → Type*} {ξ ζ : ∀ n, U n → Ω n → ℝ} (h : SDom μ ξ ζ)
    (a : ∀ n, U n → ℝ) (ha : ∀ n u, 0 < a n u) :
    SDom μ (fun n u ω => a n u * ξ n u ω) (fun n u ω => a n u * ζ n u ω) := by
  intro ε hε D hD
  filter_upwards [h ε hε D hD] with n hn u
  have e : {ω | (n : ℝ) ^ ε * (a n u * ζ n u ω) < a n u * ξ n u ω} =
      {ω | (n : ℝ) ^ ε * ζ n u ω < ξ n u ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [mul_left_comm, mul_lt_mul_iff_right₀ (ha n u)]
  rw [e]; exact hn u

variable [∀ n, IsProbabilityMeasure (μ n)]
  {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {F : ℕ → Measure ℝ} {τ₀ τ τ' Cm CZ : ℝ}

omit [∀ n, MeasurableSpace (Ω n)] in
/-- `m` on `Θ^out`: `|m| ≤ τ₀⁻¹/τ'` and `0 ≤ Im m ≤ (τ₀⁻¹/τ'²) η`. -/
theorem mdet_out_bounds {n p : ℕ} {B : Matrix (Fin p) (Fin p) ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    {F : Measure ℝ} [IsProbabilityMeasure F] (hn : 1 ≤ n) (h' : 0 < τ')
    (hp : (p : ℝ) ≤ τ₀⁻¹ * n) {z : ℂ} (hz : 0 < z.im)
    (hrepr : mdet B A z = (((p : ℝ) / n : ℝ) : ℂ) * ∫ t, ((t : ℂ) - z)⁻¹ ∂F)
    (hE : τ' ≤ Metric.infDist z.re F.support) :
    ‖mdet B A z‖ ≤ τ₀⁻¹ / τ' ∧ 0 ≤ (mdet B A z).im ∧
      (mdet B A z).im ≤ τ₀⁻¹ / τ' ^ 2 * z.im := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hy0 : 0 ≤ (p : ℝ) / n := by positivity
  have hy : (p : ℝ) / n ≤ τ₀⁻¹ := by rwa [div_le_iff₀ hn0]
  obtain ⟨h1, h2⟩ := im_transform_le (F := F) h' hz hE
  have h3 := norm_transform_le (F := F) h' hE
  rw [hrepr]
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hy0, div_eq_mul_inv τ₀⁻¹]
    exact mul_le_mul hy h3 (norm_nonneg _) (hy0.trans hy)
  · rw [Complex.im_ofReal_mul]; exact mul_nonneg hy0 h1
  · rw [Complex.im_ofReal_mul]
    calc (p : ℝ) / n * (∫ t, ((t : ℂ) - z)⁻¹ ∂F).im ≤ τ₀⁻¹ * (z.im / τ' ^ 2) :=
          mul_le_mul hy h2 h1 (hy0.trans hy)
      _ = _ := by ring

/-- Real energies with `|E| ≤ τ⁻¹` and support distance at least τ', at positive sizes. -/
abbrev lineLab (F : ℕ → Measure ℝ) (τ τ' : ℝ) (n : ℕ) : Type :=
  {E : ℝ // 1 ≤ n ∧ |E| ≤ τ⁻¹ ∧ τ' ≤ Metric.infDist E (F n).support}

/-- `E + i n^{-1+ε}`. -/
noncomputable def linePt (F : ℕ → Measure ℝ) (τ τ' ε : ℝ) (n : ℕ) (E : lineLab F τ τ' n) : ℂ :=
  ⟨E.1, (n : ℝ) ^ (-1 + ε)⟩

theorem linePt_mem (hτ : 0 < τ) (hτ1 : τ ≤ 1) {ε : ℝ} (hε : ε ≤ 1) (n : ℕ)
    (E : lineLab F τ τ' n) : linePt F τ τ' ε n E ∈ outEps (F n) τ τ' ε n := by
  refine ⟨E.2.1, E.2.2.1, E.2.2.2, le_rfl, ?_⟩
  exact (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast E.2.1) (by linarith)).trans
    ((one_le_inv₀ hτ).mpr hτ1)

/-- Comparison, a Stieltjes representation, truncation closeness and a norm bound imply
`nη Im m_n(E + iη) ≺ n^{-τ/16}` at `η = n^{-1+τ/16}` uniformly over exterior energies. -/
theorem im_mn_small (Z Zt : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ)
    (h0 : 0 < τ₀) (h01 : τ₀ ≤ 1) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (h' : 0 < τ') (h1' : τ' ≤ 1)
    (hCm : 0 ≤ Cm) (hCZ : 0 ≤ CZ)
    (hB : ∀ n, (B n)ᵀ = B n) (hA : ∀ n, (A n)ᵀ = A n) (hnA : ∀ n, ‖cx (A n)‖ ≤ τ₀⁻¹)
    (hp : ∀ n : ℕ, (p n : ℝ) ≤ τ₀⁻¹ * n) (hF : ∀ n, IsProbabilityMeasure (F n))
    (hrepr : ∀ n : ℕ, 1 ≤ n → ∀ z : ℂ, 0 < z.im →
      mdet (B n) (A n) z = (((p n : ℝ) / n : ℝ) : ℂ) * ∫ t, ((t : ℂ) - z)⁻¹ ∂(F n))
    (hclose : WHP μ fun n => {ω | ‖cx (Z n ω - Zt n ω)‖ ≤ (n : ℝ) ^ (-2 : ℝ)})
    (hnorm : WHP μ fun n => {ω | ‖cx (Zt n ω)‖ ≤ CZ})
    (hcomp : ODom μ (U := fun n => outEps (F n) τ τ' (τ / 16) n)
      (fun n u ω => mn (B n) (A n) u.1 (Zt n ω) - mdet (B n) (A n) u.1)
      (fun n u _ => compErr (U := fun n => outEps (F n) τ τ' (τ / 16) n) (fun _ u => u.1)
        (fun n u => (mdet (B n) (A n) u.1).im) (fun _ _ => 1) Cm n u)) :
    SDom μ (fun n (E : lineLab F τ τ' n) ω => (n : ℝ) * (linePt F τ τ' (τ / 16) n E).im *
        (mn (B n) (A n) (linePt F τ τ' (τ / 16) n E) (Z n ω)).im)
      (fun n _ _ => (n : ℝ) ^ (-(τ / 16))) := by
  set ε := τ / 16 with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 / 16 := by rw [hε]; linarith
  set z : ∀ n, lineLab F τ τ' n → ℂ := linePt F τ τ' ε
  set im_m : ∀ n, lineLab F τ τ' n → ℝ := fun n u => (mdet (B n) (A n) (z n u)).im
  set C1 : ℝ := τ₀⁻¹ / τ' ^ 2
  have hτ0i : 1 ≤ τ₀⁻¹ := (one_le_inv₀ h0).mpr h01
  have hC1 : 1 ≤ C1 := by
    rw [one_le_div₀ (by positivity)]
    exact (pow_le_one₀ h'.le h1').trans hτ0i
  have hKf : 0 ≤ Kfix C1 Cm := Kfix_nonneg (by linarith) hCm
  have him : ∀ n u, (z n u).im = (n : ℝ) ^ (-1 + ε) := fun _ _ => rfl
  have hpos : ∀ (n : ℕ) (_ : lineLab F τ τ' n), (0 : ℝ) < n := fun n u => by exact_mod_cast u.2.1
  have hz : ∀ n u, 0 < (z n u).im := fun n u => Real.rpow_pos_of_pos (hpos n u) _
  have hnη : ∀ (n : ℕ) u, (n : ℝ) * (z n u).im = (n : ℝ) ^ ε := fun n u => by
    rw [him, ← Real.rpow_one_add' (hpos n u).le (by linarith)]; congr 1; ring
  have hs : ∀ (n : ℕ) u, ((n : ℝ) * (z n u).im)⁻¹ = (n : ℝ) ^ (-ε) := fun n u => by
    rw [hnη, Real.rpow_neg (hpos n u).le]
  have hge1 : ∀ (n : ℕ) (_ : lineLab F τ τ' n), (1 : ℝ) ≤ n := fun n u => by exact_mod_cast u.2.1
  have hs1 : ∀ (n : ℕ) u, ((n : ℝ) * (z n u).im)⁻¹ ≤ 1 := fun n u => by
    rw [hs]; exact Real.rpow_le_one_of_one_le_of_nonpos (hge1 n u) (by linarith)
  have hm : ∀ n u, ‖mdet (B n) (A n) (z n u)‖ ≤ τ₀⁻¹ / τ' ∧ 0 ≤ im_m n u ∧
      im_m n u ≤ C1 * (z n u).im := fun n u => by
    have := hF n
    exact mdet_out_bounds u.2.1 h' (hp n) (hz n u) (hrepr n u.2.1 _ (hz n u)) u.2.2.2
  -- the comparison on the line
  have hY : SDom μ (fun n (u : lineLab F τ τ' n) ω =>
      ‖mn (B n) (A n) (z n u) (Zt n ω) - mdet (B n) (A n) (z n u)‖)
      (fun n u _ => compErr z im_m (fun _ _ => 1) Cm n u) :=
    SDom.comap hcomp fun n u => ⟨z n u, linePt_mem hτ hτ1 (by linarith) n u⟩
  have hR : ∀ (n : ℕ) u, (n : ℝ) * (z n u).im * compErr z im_m (fun _ _ => 1) Cm n u ≤
      Kfix C1 Cm * ((n : ℝ) * (z n u).im)⁻¹ := fun n u => by
    refine compErr_le hC1 hCm u.2.1 (hz n u) (hs1 n u) ?_ ?_ (hm n u).2.1 (hm n u).2.2
    · rw [hs, him]; exact Real.rpow_le_rpow_of_exponent_le (hge1 n u) (by linarith)
    · rw [hs]; exact Real.rpow_le_rpow_of_exponent_le (hge1 n u) (by linarith)
  have hnη1 : ∀ (n : ℕ) u, 1 ≤ (n : ℝ) * (z n u).im := fun n u => by
    rw [hnη]; exact Real.one_le_rpow (hge1 n u) hε0.le
  -- the difference of `m_n` and `m̃_n`
  set K : ℝ := 1 + τ₀⁻¹ + CZ + τ₀⁻¹ / τ' + Kfix C1 Cm
  have hKa : 0 ≤ τ₀⁻¹ / τ' := by positivity
  have hmt : SDom μ (fun n (u : lineLab F τ τ' n) ω => ‖mn (B n) (A n) (z n u) (Zt n ω)‖)
      (fun _ _ _ => K) := by
    have h1 : SDom μ (fun n (u : lineLab F τ τ' n) (_ : Ω n) => ‖mdet (B n) (A n) (z n u)‖)
        (fun _ _ _ => τ₀⁻¹ / τ') := SDom.of_le (fun _ _ _ => hKa) fun n u _ => (hm n u).1
    have h2 := (h1.add hY).mono_right (ζ' := fun _ _ _ => K) (fun n u ω => by
      have h3 := hR n u
      have h4 : Kfix C1 Cm * ((n : ℝ) * (z n u).im)⁻¹ ≤ Kfix C1 Cm :=
        mul_le_of_le_one_right hKf (hs1 n u)
      have h5 : compErr z im_m (fun _ _ => 1) Cm n u ≤ Kfix C1 Cm := by
        by_contra hc
        push Not at hc
        nlinarith [hnη1 n u]
      simp only [K]
      linarith)
    refine h2.mono_left fun n u ω => ?_
    have := norm_add_le (mdet (B n) (A n) (z n u))
      (mn (B n) (A n) (z n u) (Zt n ω) - mdet (B n) (A n) (z n u))
    rwa [add_sub_cancel] at this
  have hηn : ∀ (n : ℕ) (u : lineLab F τ τ' n), (n : ℝ)⁻¹ ≤ (z n u).im := fun n u => by
    rw [him, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (hge1 n u) (by linarith)
  have hηK : ∀ n u, (z n u).im ≤ K := fun n u => by
    have : (z n u).im ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (hge1 n u) (by linarith)
    simp only [K]; linarith
  have hdiff := untrunc_avg_sdom (U := lineLab F τ τ') (z := z) Z Zt (K := K)
    (by simp only [K]; linarith) hB hA
    (fun n => (hnA n).trans (by simp only [K]; linarith)) hz hηn hηK
    (fun n => (hp n).trans (mul_le_mul_of_nonneg_right (by simp only [K]; linarith)
      (Nat.cast_nonneg n))) hclose
    (fun D hD => (hnorm D hD).mono fun n hn => (measureReal_mono (Set.compl_subset_compl.mpr
      fun ω (hω : ‖cx (Zt n ω)‖ ≤ CZ) => hω.trans (by simp only [K]; linarith))).trans hn) hmt
  -- assembly
  have h1 : SDom μ (fun n (u : lineLab F τ τ' n) (_ : Ω n) => (n : ℝ) * (z n u).im * im_m n u)
      (fun n _ _ => C1 * (n : ℝ) ^ (-ε)) := by
    refine SDom.of_le (fun n _ _ => mul_nonneg (by linarith)
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)) fun n u _ => ?_
    have h2 : (n : ℝ) * (z n u).im * (z n u).im ≤ (n : ℝ) ^ (-ε) := by
      rw [hnη, him, ← Real.rpow_add (hpos n u)]
      exact Real.rpow_le_rpow_of_exponent_le (hge1 n u) (by linarith)
    calc (n : ℝ) * (z n u).im * im_m n u ≤ (n : ℝ) * (z n u).im * (C1 * (z n u).im) :=
          mul_le_mul_of_nonneg_left (hm n u).2.2 (mul_pos (hpos n u) (hz n u)).le
      _ = C1 * ((n : ℝ) * (z n u).im * (z n u).im) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by linarith)
  have ha : ∀ (n : ℕ) u, 0 < (n : ℝ) * (z n u).im := fun n u => mul_pos (hpos n u) (hz n u)
  have h2 := (hY.det_mul_left (fun n u => (n : ℝ) * (z n u).im) ha).mono_right
    (ζ' := fun n _ _ => Kfix C1 Cm * (n : ℝ) ^ (-ε)) (fun n u ω => by rw [← hs n u]; exact hR n u)
  have h3 := (hdiff.det_mul_left (fun n u => (n : ℝ) * (z n u).im) ha).mono_right
    (ζ' := fun n _ _ => (n : ℝ) ^ (-ε)) (fun n u ω => by
      have hn := hpos n u
      have hzu := hz n u
      have e : (n : ℝ) * (z n u).im * ((n : ℝ) ^ 2 * (z n u).im)⁻¹ = (n : ℝ) ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one]; field_simp
      show (n : ℝ) * (z n u).im * ((n : ℝ) ^ 2 * (z n u).im)⁻¹ ≤ _
      rw [e]
      exact Real.rpow_le_rpow_of_exponent_le (hge1 n u) (by linarith))
  refine SDom.of_const_mul (C1 + Kfix C1 Cm + 1)
    (fun n _ _ => Real.rpow_nonneg (Nat.cast_nonneg n) _) ?_
  refine (((h1.add h2).add h3).mono_right (fun n u ω => le_of_eq (by ring))).mono_left
    fun n u ω => ?_
  have hane := (ha n u).le
  rw [← mul_add, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hane
  have e : mn (B n) (A n) (z n u) (Z n ω) = mdet (B n) (A n) (z n u) +
      (mn (B n) (A n) (z n u) (Zt n ω) - mdet (B n) (A n) (z n u)) +
      (mn (B n) (A n) (z n u) (Z n ω) - mn (B n) (A n) (z n u) (Zt n ω)) := by ring
  have e2 := congrArg Complex.im e
  rw [Complex.add_im, Complex.add_im] at e2
  refine e2.le.trans ?_
  exact add_le_add (add_le_add le_rfl ((le_abs_self _).trans (Complex.abs_im_le_norm _)))
    ((le_abs_self _).trans (Complex.abs_im_le_norm _))

/-- The absolute value of a real eigenvalue is at most the complexified operator norm. -/
theorem abs_le_norm_of_mem_spectrum {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℝ}
    {x : ℝ} (hx : x ∈ spectrum ℝ H) : |x| ≤ ‖cx H‖ := by
  have h1 := spectrum.norm_le_norm_mul_of_mem (mem_spectrum_cx hx)
  have h2 : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
    rcases isEmpty_or_nonempty ι with h | h
    · rw [Subsingleton.elim (1 : Matrix ι ι ℂ) 0, norm_zero]; exact zero_le_one
    · exact norm_one.le
  exact h1.trans (mul_le_of_le_one_right (norm_nonneg _) h2)

/-- `‖H‖ ≤ ‖A‖‖Z‖² + ‖B‖`. -/
theorem norm_hmat_le {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
    (B : Matrix p p ℝ) (A : Matrix n n ℝ) (Z : Matrix n p ℝ) :
    ‖cx (Zᵀ * A * Z + B)‖ ≤ ‖cx B‖ + ‖cx A‖ * ‖cx Z‖ ^ 2 := by
  have e : (cx Z)ᵀ = (cx Z)ᴴ := by ext i j; simp
  rw [cx_hmat, e]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  calc ‖(cx Z)ᴴ * cx A * cx Z‖ ≤ ‖(cx Z)ᴴ‖ * ‖cx A‖ * ‖cx Z‖ :=
        (Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ = _ := by rw [Matrix.l2_opNorm_conjTranspose]; ring

/-- Under the matrix norm and aspect ratio bounds, a Stieltjes representation,
truncation closeness, a truncated norm bound and exterior comparison imply that H
has no eigenvalue at distance at least τ' from the support, with high probability. -/
theorem fixed_distance (Z Zt : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ)
    (h0 : 0 < τ₀) (h01 : τ₀ ≤ 1) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (h' : 0 < τ') (h1' : τ' ≤ 1)
    (hCm : 0 ≤ Cm) (hCZ : 0 ≤ CZ) (hτC : τ₀⁻¹ + τ₀⁻¹ * (CZ + 1) ^ 2 ≤ τ⁻¹)
    (hB : ∀ n, (B n)ᵀ = B n) (hA : ∀ n, (A n)ᵀ = A n) (hnA : ∀ n, ‖cx (A n)‖ ≤ τ₀⁻¹)
    (hnB : ∀ n, ‖cx (B n)‖ ≤ τ₀⁻¹)
    (hp : ∀ n : ℕ, (p n : ℝ) ≤ τ₀⁻¹ * n) (hF : ∀ n, IsProbabilityMeasure (F n))
    (hrepr : ∀ n : ℕ, 1 ≤ n → ∀ z : ℂ, 0 < z.im →
      mdet (B n) (A n) z = (((p n : ℝ) / n : ℝ) : ℂ) * ∫ t, ((t : ℂ) - z)⁻¹ ∂(F n))
    (hclose : WHP μ fun n => {ω | ‖cx (Z n ω - Zt n ω)‖ ≤ (n : ℝ) ^ (-2 : ℝ)})
    (hnorm : WHP μ fun n => {ω | ‖cx (Zt n ω)‖ ≤ CZ})
    (hcomp : ODom μ (U := fun n => outEps (F n) τ τ' (τ / 16) n)
      (fun n u ω => mn (B n) (A n) u.1 (Zt n ω) - mdet (B n) (A n) u.1)
      (fun n u _ => compErr (U := fun n => outEps (F n) τ τ' (τ / 16) n) (fun _ u => u.1)
        (fun n u => (mdet (B n) (A n) u.1).im) (fun _ _ => 1) Cm n u)) :
    WHP μ fun n => {ω | ∀ x ∈ spectrum ℝ ((Z n ω)ᵀ * A n * Z n ω + B n),
      Metric.infDist x (F n).support < τ'} := by
  have hsmall := im_mn_small Z Zt h0 h01 hτ hτ1 h' h1' hCm hCZ hB hA hnA hp hF hrepr hclose
    hnorm hcomp
  have hex := exclusion_of_subset (z := linePt F τ τ' (τ / 16)) Z hB hA
    (S := fun n => {x | |x| ≤ τ⁻¹ ∧ τ' ≤ Metric.infDist x (F n).support})
    (c := τ / 16) (L := τ⁻¹) (by positivity) (by positivity)
    (by
      filter_upwards [eventually_ge_atTop 1] with n hn x hx
      exact ⟨hx.1, ⟨x, hn, hx.1, hx.2⟩, rfl⟩)
    (Eventually.of_forall fun n u => by
      show (n : ℝ)⁻¹ ≤ (n : ℝ) ^ (-1 + τ / 16)
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast u.2.1) (by linarith))
    hsmall
  intro D hD
  filter_upwards [(hex.inter (hclose.inter hnorm)) D hD, eventually_one_le_natCast] with n hn hn1
  refine (measureReal_mono (Set.compl_subset_compl.mpr ?_)).trans hn
  rintro ω ⟨h1, h2, h3⟩ x hx
  have h2' : ‖cx (Z n ω - Zt n ω)‖ ≤ (n : ℝ) ^ (-2 : ℝ) := h2
  have h3' : ‖cx (Zt n ω)‖ ≤ CZ := h3
  have h4 : ‖cx (Z n ω)‖ ≤ CZ + 1 := by
    have e : cx (Z n ω) = cx (Zt n ω) + cx (Z n ω - Zt n ω) := by ext i j; simp
    have h5 : (n : ℝ) ^ (-2 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add h3' (h2'.trans h5))
  have h5 : |x| ≤ τ⁻¹ := by
    refine ((abs_le_norm_of_mem_spectrum hx).trans (norm_hmat_le _ _ _)).trans (le_trans ?_ hτC)
    have := hnB n
    have := hnA n
    gcongr
  by_contra hc
  exact h1 x hx ⟨h5, not_lt.mp hc⟩

end Prob

end AnisotropicLocalLaws
