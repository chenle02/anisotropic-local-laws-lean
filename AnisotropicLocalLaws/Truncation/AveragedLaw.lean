import AnisotropicLocalLaws.Truncation.Untruncation

/-! # Averaged error bounds from moment comparison

`moments_of_sdom` converts stochastic domination with polynomial bounds into moment bounds.
`chi_free_of_comparison` transfers domination through a Green function moment comparison
of the type used by Yang. `chi_free_on_S` gives averaged scale 1/(nη) on a domain.
`chi_free_untrunc` transfers that bound between sufficiently close random matrices.
-/

open MeasureTheory Filter Finset
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section Det

/-- **`g ≥ τη` near an edge:** `√(|E - e| + η) ≥ τη` when `0 < τ ≤ 1` and `0 < η ≤ τ⁻¹`. -/
theorem tau_eta_le_sqrt {τ η κ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hη : 0 < η) (hητ : η ≤ τ⁻¹)
    (hκ : 0 ≤ κ) : τ * η ≤ √(κ + η) := by
  have h1 : τ * η ≤ 1 := by
    calc τ * η ≤ τ * τ⁻¹ := mul_le_mul_of_nonneg_left hητ hτ.le
      _ = 1 := mul_inv_cancel₀ hτ.ne'
  have h0 : 0 ≤ τ * η := by positivity
  calc τ * η = √((τ * η) ^ 2) := (Real.sqrt_sq h0).symm
    _ ≤ √(κ + η) := Real.sqrt_le_sqrt (by nlinarith)

/-- **`g ≡ 1 ≥ τη`** on a bulk or outside subdomain, since `η ≤ τ⁻¹`. -/
theorem tau_eta_le_one {τ η : ℝ} (hτ : 0 < τ) (hητ : η ≤ τ⁻¹) : τ * η ≤ 1 := by
  calc τ * η ≤ τ * τ⁻¹ := mul_le_mul_of_nonneg_left hητ hτ.le
    _ = 1 := mul_inv_cancel₀ hτ.ne'

/-- **The averaged bound for `Ž^m`:** `χ_m²/(g + χ_m) + (nη)⁻¹ ≤ (C_m²/τ + 1)(nη)⁻¹` when
`χ_m² = C_m²/n` and `g ≥ τη`. -/
theorem Kc_le {n η g τ Cm χm : ℝ} (hn : 0 < n) (hη : 0 < η) (hτ : 0 < τ) (hg : τ * η ≤ g)
    (hχm : 0 ≤ χm) (hχsq : χm ^ 2 = Cm ^ 2 / n) :
    χm ^ 2 / (g + χm) + (n * η)⁻¹ ≤ (Cm ^ 2 / τ + 1) * (n * η)⁻¹ := by
  have h1 : χm ^ 2 / (g + χm) ≤ χm ^ 2 / (τ * η) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  have h2 : χm ^ 2 / (τ * η) = Cm ^ 2 / τ * (n * η)⁻¹ := by
    rw [hχsq]; field_simp
  rw [add_mul, one_mul]
  linarith

/-- **`ϱ_J² + J² ≤ C (nη)⁻¹`** with `x = (nη)⁻¹ ≤ 1`, when `Im m + J ≤ C` and
`J ≤ c_J Ψ`, `Ψ = √(Im m · x) + x`. -/
theorem rho_J_le {x im J C cJ : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (him : 0 ≤ im) (hJ : 0 ≤ J)
    (hC : im + J ≤ C) (hJΨ : J ≤ cJ * (√(im * x) + x)) :
    (im + J) * x + J ^ 2 ≤ (C + 2 * cJ ^ 2 * (C + 1)) * x := by
  have hs : (√(im * x)) ^ 2 = im * x := Real.sq_sqrt (by positivity)
  have hs0 := Real.sqrt_nonneg (im * x)
  have himC : im ≤ C := by linarith
  have hΨ : (√(im * x) + x) ^ 2 ≤ 2 * (C + 1) * x := by
    nlinarith [sq_nonneg (√(im * x) - x), mul_le_mul_of_nonneg_right himC hx.le,
      mul_le_mul_of_nonneg_left hx1 hx.le]
  have hJ2 : J ^ 2 ≤ (cJ * (√(im * x) + x)) ^ 2 := pow_le_pow_left₀ hJ hJΨ 2
  rw [mul_pow] at hJ2
  nlinarith [mul_le_mul_of_nonneg_right hC hx.le, mul_le_mul_of_nonneg_left hΨ (sq_nonneg cJ)]

end Det

section Prob
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {U : ℕ → Type*}

/-- Stochastic domination at a nonnegative scale with a polynomial lower bound,
a deterministic polynomial bound, and integrable even powers imply domination
of each even moment by the corresponding power of the scale. -/
theorem moments_of_sdom {Y : ∀ n, U n → Ω n → ℂ} {ψ : ∀ n, U n → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hψ0 : ∀ n u, 0 ≤ ψ n u)
    (hψ : ∀ᶠ n : ℕ in atTop, ∀ u, (n : ℝ) ^ (-C) ≤ ψ n u)
    (hbdd : ∀ᶠ n : ℕ in atTop, ∀ u ω, ‖Y n u ω‖ ≤ (n : ℝ) ^ C)
    (hint : ∀ k : ℕ, 1 ≤ k → ∀ n u, Integrable (fun ω => ‖Y n u ω‖ ^ (2 * k)) (μ n))
    (h : ODom μ Y (fun n u _ => ψ n u)) (k : ℕ) (hk : 1 ≤ k) :
    DDom (fun n u => ∫ ω, ‖Y n u ω‖ ^ (2 * k) ∂(μ n)) (fun n u => ψ n u ^ (2 * k)) := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  refine SDom.expectation (ξ := fun n u ω => ‖Y n u ω‖ ^ (2 * k))
    (ψ := fun n u => ψ n u ^ (2 * k)) (C := 4 * k * C) (by positivity)
    (fun n u ω => by positivity) (fun n u => ?_) ?_ ?_
    (SDom.pow (fun n u ω => norm_nonneg _) (fun n u ω => hψ0 n u) h (2 * k))
  · refine (memLp_two_iff_integrable_sq (hint k hk n u).aestronglyMeasurable).mpr ?_
    have e : (fun ω => (‖Y n u ω‖ ^ (2 * k)) ^ 2) = fun ω => ‖Y n u ω‖ ^ (2 * (2 * k)) := by
      funext ω; rw [← pow_mul]; ring_nf
    rw [e]
    exact hint (2 * k) (by omega) n u
  · filter_upwards [hψ, eventually_one_le_natCast] with n h1 hn u
    have h0 : (0 : ℝ) ≤ n := by linarith
    calc (n : ℝ) ^ (-(4 * k * C)) ≤ (n : ℝ) ^ (-C * (2 * k : ℕ)) :=
          Real.rpow_le_rpow_of_exponent_le hn (by push_cast; nlinarith)
      _ = ((n : ℝ) ^ (-C)) ^ (2 * k) := by rw [Real.rpow_mul h0, Real.rpow_natCast]
      _ ≤ ψ n u ^ (2 * k) := pow_le_pow_left₀ (Real.rpow_nonneg h0 _) (h1 u) _
  · filter_upwards [hbdd, eventually_one_le_natCast] with n h1 hn u
    have h0 : (0 : ℝ) ≤ n := by linarith
    have hpt : ∀ ω, (‖Y n u ω‖ ^ (2 * k)) ^ 2 ≤ (n : ℝ) ^ (4 * k * C) := by
      intro ω
      calc (‖Y n u ω‖ ^ (2 * k)) ^ 2 = ‖Y n u ω‖ ^ ((2 * (2 * k) : ℕ)) := by
            rw [← pow_mul]; ring_nf
        _ ≤ ((n : ℝ) ^ C) ^ ((2 * (2 * k) : ℕ)) := pow_le_pow_left₀ (norm_nonneg _) (h1 u ω) _
        _ = (n : ℝ) ^ (4 * k * C) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul h0]; push_cast; ring_nf
    calc ∫ ω, (‖Y n u ω‖ ^ (2 * k)) ^ 2 ∂(μ n) ≤ ∫ _ω, (n : ℝ) ^ (4 * k * C) ∂(μ n) :=
          integral_mono_of_nonneg (Eventually.of_forall fun ω => by positivity)
            (integrable_const _) (Eventually.of_forall hpt)
      _ = (n : ℝ) ^ (4 * k * C) := by simp

/-- If even moments of Y are dominated by those of Yc plus R to the same power,
and Yc is dominated at scale Kc ≤ R with the stated polynomial and integrability
bounds, then Y is dominated at scale R. -/
theorem chi_free_of_comparison {Y Yc : ∀ n, U n → Ω n → ℂ} {R Kc : ∀ n, U n → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hKc0 : ∀ n u, 0 ≤ Kc n u) (hKcR : ∀ n u, Kc n u ≤ R n u)
    (hKc : ∀ᶠ n : ℕ in atTop, ∀ u, (n : ℝ) ^ (-C) ≤ Kc n u)
    (hbdd : ∀ᶠ n : ℕ in atTop, ∀ u ω, ‖Yc n u ω‖ ≤ (n : ℝ) ^ C)
    (hintc : ∀ k : ℕ, 1 ≤ k → ∀ n u, Integrable (fun ω => ‖Yc n u ω‖ ^ (2 * k)) (μ n))
    (hint : ∀ k : ℕ, 1 ≤ k → ∀ n u, Integrable (fun ω => ‖Y n u ω‖ ^ (2 * k)) (μ n))
    (hYc : ODom μ Yc (fun n u _ => Kc n u))
    (hcomp : ∀ k : ℕ, 1 ≤ k → DDom (fun n u => ∫ ω, ‖Y n u ω‖ ^ (2 * k) ∂(μ n))
      (fun n u => ∫ ω, ‖Yc n u ω‖ ^ (2 * k) ∂(μ n) + R n u ^ (2 * k))) :
    ODom μ Y (fun n u _ => R n u) := by
  have hR0 : ∀ n u, 0 ≤ R n u := fun n u => (hKc0 n u).trans (hKcR n u)
  refine SDom.of_const_mul 2 (fun n u _ => hR0 n u) ?_
  refine moment_criterion (ψ := fun n u => 2 * R n u) (fun n u => by have := hR0 n u; positivity)
    hint fun k hk => ?_
  have hm := moments_of_sdom hC hKc0 hKc hbdd hintc hYc k hk
  intro ε hε
  filter_upwards [hcomp k hk (ε / 2) (by linarith), hm (ε / 2) (by linarith),
    eventually_one_le_natCast] with n h1 h2 hn u
  have h0 : (0 : ℝ) < n := lt_of_lt_of_le one_pos hn
  set x := (n : ℝ) ^ (ε / 2) with hx
  have hx1 : 1 ≤ x := Real.one_le_rpow hn (by linarith)
  have e : (n : ℝ) ^ ε = x * x := by rw [hx, ← Real.rpow_add h0]; congr 1; ring
  have hKR : Kc n u ^ (2 * k) ≤ R n u ^ (2 * k) := pow_le_pow_left₀ (hKc0 n u) (hKcR n u) _
  have hRk : 0 ≤ R n u ^ (2 * k) := pow_nonneg (hR0 n u) _
  have h2pow : 2 * R n u ^ (2 * k) ≤ (2 * R n u) ^ (2 * k) := by
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ hRk
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (2 * k) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h3 : ∫ ω, ‖Yc n u ω‖ ^ (2 * k) ∂(μ n) ≤ x * R n u ^ (2 * k) :=
    (h2 u).trans (mul_le_mul_of_nonneg_left hKR (by linarith))
  calc ∫ ω, ‖Y n u ω‖ ^ (2 * k) ∂(μ n)
      ≤ x * (∫ ω, ‖Yc n u ω‖ ^ (2 * k) ∂(μ n) + R n u ^ (2 * k)) := h1 u
    _ ≤ x * (x * R n u ^ (2 * k) + R n u ^ (2 * k)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    _ ≤ x * x * (2 * R n u ^ (2 * k)) := by
        nlinarith [mul_nonneg (mul_nonneg hRk (by linarith : (0 : ℝ) ≤ x))
          (by linarith : (0 : ℝ) ≤ x - 1)]
    _ ≤ (n : ℝ) ^ ε * (2 * R n u) ^ (2 * k) := by
        rw [e]; exact mul_le_mul_of_nonneg_left h2pow (by nlinarith)

/-- `(nη)⁻¹ ≥ n^{-2}` for large `n`, when `η ≤ τ⁻¹`. -/
theorem inv_neta_ge {τ : ℝ} (z : ∀ n, U n → ℂ) (hz : ∀ n u, 0 < (z n u).im)
    (hηK : ∀ n u, (z n u).im ≤ τ⁻¹) :
    ∀ᶠ n : ℕ in atTop, ∀ u, (n : ℝ) ^ (-(2 : ℝ)) ≤ ((n : ℝ) * (z n u).im)⁻¹ := by
  filter_upwards [eventually_le_rpow τ⁻¹ one_pos, eventually_one_le_natCast] with n h1 hn u
  have h0 : (0 : ℝ) < n := lt_of_lt_of_le one_pos hn
  rw [Real.rpow_one] at h1
  rw [Real.rpow_neg h0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  refine inv_anti₀ (mul_pos h0 (hz n u)) ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left ((hηK n u).trans h1) h0.le

/-- Moment comparison, domination of Yc at the bounded-entry averaged scale,
and the stated control-scale and height bounds give domination of Y by `1/(nη)`. -/
theorem chi_free_on_S {Y Yc : ∀ n, U n → Ω n → ℂ} (z : ∀ n, U n → ℂ) (im_m g J : ∀ n, U n → ℝ)
    {τ Cm C cJ : ℝ} (hτ : 0 < τ) (hCm : 0 ≤ Cm)
    (hz : ∀ n u, 0 < (z n u).im) (hη : ∀ (n : ℕ) u, (n : ℝ)⁻¹ ≤ (z n u).im)
    (hηK : ∀ n u, (z n u).im ≤ τ⁻¹) (hg : ∀ n u, τ * (z n u).im ≤ g n u)
    (him : ∀ n u, 0 ≤ im_m n u) (hJ0 : ∀ n u, 0 ≤ J n u)
    (hImJ : ∀ n u, im_m n u + J n u ≤ C) (hJΨ : ∀ n u, J n u ≤ cJ * PsiT z im_m n u)
    (hbdd : ∀ᶠ n : ℕ in atTop, ∀ u ω, ‖Yc n u ω‖ ≤ (n : ℝ) ^ (2 : ℝ))
    (hintc : ∀ k : ℕ, 1 ≤ k → ∀ n u, Integrable (fun ω => ‖Yc n u ω‖ ^ (2 * k)) (μ n))
    (hint : ∀ k : ℕ, 1 ≤ k → ∀ n u, Integrable (fun ω => ‖Y n u ω‖ ^ (2 * k)) (μ n))
    (hYc : ODom μ Yc (fun n u _ => (Cm * (n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 /
      (g n u + Cm * (n : ℝ) ^ (-(1 / 2 : ℝ))) + ((n : ℝ) * (z n u).im)⁻¹))
    (hcomp : ∀ k : ℕ, 1 ≤ k → DDom (fun n u => ∫ ω, ‖Y n u ω‖ ^ (2 * k) ∂(μ n))
      (fun n u => ∫ ω, ‖Yc n u ω‖ ^ (2 * k) ∂(μ n) +
        (rho2 z im_m J n u + J n u ^ 2 + ((Cm * (n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 /
          (g n u + Cm * (n : ℝ) ^ (-(1 / 2 : ℝ))) + ((n : ℝ) * (z n u).im)⁻¹)) ^ (2 * k))) :
    ODom μ Y (fun n u _ => ((n : ℝ) * (z n u).im)⁻¹) := by
  set χm : ℕ → ℝ := fun n => Cm * (n : ℝ) ^ (-(1 / 2 : ℝ)) with hχm
  set Kc : ∀ n, U n → ℝ := fun n u => χm n ^ 2 / (g n u + χm n) + ((n : ℝ) * (z n u).im)⁻¹
  have hχ0 : ∀ n, 0 ≤ χm n := fun n => mul_nonneg hCm (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hg0 : ∀ n u, 0 < g n u := fun n u => lt_of_lt_of_le (mul_pos hτ (hz n u)) (hg n u)
  have hinv0 : ∀ (n : ℕ) u, 0 ≤ ((n : ℝ) * (z n u).im)⁻¹ := fun n u =>
    inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg n) (hz n u).le)
  have hKc0 : ∀ n u, 0 ≤ Kc n u := fun n u => by
    have := hχ0 n; have := hg0 n u; have := hinv0 n u
    positivity
  have hrho0 : ∀ n u, 0 ≤ rho2 z im_m J n u := fun n u => by
    unfold rho2 nrho
    have := him n u; have := hJ0 n u; have := hz n u
    positivity
  have hY := chi_free_of_comparison (R := fun n u => rho2 z im_m J n u + J n u ^ 2 + Kc n u)
    (Kc := Kc) (C := 2) (by norm_num) hKc0
    (fun n u => by have := hrho0 n u; nlinarith [sq_nonneg (J n u)])
    (by
      filter_upwards [inv_neta_ge z hz hηK] with n hn u
      have : 0 ≤ χm n ^ 2 / (g n u + χm n) := by
        have := hχ0 n; have := hg0 n u
        positivity
      exact (hn u).trans (by show _ ≤ Kc n u; simp only [Kc]; linarith))
    hbdd hintc hint hYc hcomp
  set Ctot : ℝ := C + 2 * cJ ^ 2 * (C + 1) + (Cm ^ 2 / τ + 1)
  refine SDom.of_const_mul Ctot (fun n u _ => hinv0 n u) (hY.mono_right_ev ?_)
  filter_upwards [eventually_natCast_pos] with n hn u ω
  have hzu := hz n u
  set x := ((n : ℝ) * (z n u).im)⁻¹ with hx
  have hx0 : 0 < x := inv_pos.mpr (mul_pos hn hzu)
  have hx1 : x ≤ 1 := by
    rw [hx]
    refine inv_le_one_of_one_le₀ ?_
    have := hη n u
    calc (1 : ℝ) = (n : ℝ) * (n : ℝ)⁻¹ := (mul_inv_cancel₀ hn.ne').symm
      _ ≤ (n : ℝ) * (z n u).im := mul_le_mul_of_nonneg_left this hn.le
  have hK : Kc n u ≤ (Cm ^ 2 / τ + 1) * x := by
    refine Kc_le hn hzu hτ (hg n u) (hχ0 n) ?_
    simp only [hχm]
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-(1 / 2 : ℝ))), ← Real.rpow_mul hn.le]
    norm_num
    rw [Real.rpow_neg_one, div_eq_mul_inv]
  have hrho : rho2 z im_m J n u = (im_m n u + J n u) * x := by
    unfold rho2 nrho
    rw [hx]
    field_simp
  have hPsi : PsiT z im_m n u = √(im_m n u * x) + x := by
    unfold PsiT
    rw [hx]
    congr 2
    field_simp
  have hRJ := rho_J_le hx0 hx1 (him n u) (hJ0 n u) (hImJ n u) (hPsi ▸ hJΨ n u)
  show rho2 z im_m J n u + J n u ^ 2 + Kc n u ≤ Ctot * x
  rw [hrho]
  simp only [Ctot]
  nlinarith

end Prob

section Apply
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {U : ℕ → Type*} {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {z : ∀ n, U n → ℂ}

/-- An averaged law of scale `1/(nη)` transfers from Zt to Z when their norm
difference is at most n⁻² with high probability, Zt is bounded with high probability,
and its empirical transform is stochastically bounded. -/
theorem chi_free_untrunc (Z Zt : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ) {K : ℝ} (hK : 1 ≤ K)
    (hB : ∀ n, (B n)ᵀ = B n) (hA : ∀ n, (A n)ᵀ = A n) (hAK : ∀ n, ‖(A n).map Complex.ofReal‖ ≤ K)
    (hz : ∀ n u, 0 < (z n u).im) (hη : ∀ (n : ℕ) u, (n : ℝ)⁻¹ ≤ (z n u).im)
    (hηK : ∀ n u, (z n u).im ≤ K) (hp : ∀ n : ℕ, (p n : ℝ) ≤ K * n)
    (hclose : WHP μ fun n => {ω | ‖(Z n ω - Zt n ω).map Complex.ofReal‖ ≤ (n : ℝ) ^ (-2 : ℝ)})
    (hnorm : WHP μ fun n => {ω | ‖(Zt n ω).map Complex.ofReal‖ ≤ K})
    (hmt : SDom μ (fun n u ω => ‖mn (B n) (A n) (z n u) (Zt n ω)‖) (fun _ _ _ => K))
    (htr : SDom μ (fun n u ω => ‖mn (B n) (A n) (z n u) (Zt n ω) - mdet (B n) (A n) (z n u)‖)
      (fun n u _ => ((n : ℝ) * (z n u).im)⁻¹)) :
    SDom μ (fun n u ω => ‖mn (B n) (A n) (z n u) (Z n ω) - mdet (B n) (A n) (z n u)‖)
      (fun n u _ => ((n : ℝ) * (z n u).im)⁻¹) := by
  have hinv0 : ∀ (n : ℕ) u, 0 ≤ ((n : ℝ) * (z n u).im)⁻¹ := fun n u =>
    inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg n) (hz n u).le)
  refine untrunc_transfer_avg (fun n u ω => mn (B n) (A n) (z n u) (Z n ω))
    (fun n u => mdet (B n) (A n) (z n u)) (fun n u => ((n : ℝ) * (z n u).im)⁻¹)
    (fun n u => (z n u).im) hinv0 (fun n u => inv_sq_le_inv n (hz n u)) (c := 1)
    (fun ε hε => ⟨fun n u ω => mn (B n) (A n) (z n u) (Zt n ω), ?_,
      untrunc_avg_sdom Z Zt hK hB hA hAK hz hη hηK hp hclose hnorm hmt⟩)
  refine htr.mono_right_ev ?_
  filter_upwards [eventually_one_le_natCast] with n hn u ω
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ ε := Real.one_le_rpow hn hε.le
  have := hinv0 n u
  show ((n : ℝ) * (z n u).im)⁻¹ ≤ 1 * (n : ℝ) ^ ε * ((n : ℝ) * (z n u).im)⁻¹
  nlinarith

end Apply

end AnisotropicLocalLaws
