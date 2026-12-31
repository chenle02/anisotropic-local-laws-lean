import AnisotropicLocalLaws.BoundedSupport.ResidualBounds

/-! # Stability transfer and deterministic improvement of errors

`stab_transfer` turns a residual bound into a scalar error bound using stability.
`self_improving_abstract` also controls an auxiliary scalar error and matrix observables.
`adm_PhiT` verifies admissible error profiles, and `iter_rpow` bounds a square-root iteration.
-/


open MeasureTheory Filter Finset
open scoped BigOperators

namespace AnisotropicLocalLaws

/-! ### Transfer through scalar stability -/

section Transfer
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {U : ℕ → Type*}

/-- Stability along finite sets: an admissible residual profile `δ` bounds the error
by `C0*δ/(g + √δ)` at each point. -/
def GStab (L : ∀ n, U n → Finset (U n)) (Adm : ∀ n, (U n → ℝ) → Prop)
    (Λ Dl : ∀ n, U n → Ω n → ℝ) (g : ∀ n, U n → ℝ) (C0 : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ δ : U n → ℝ, Adm n δ → ∀ u ω,
    (∀ w ∈ L n u, Dl n w ω ≤ δ w) → Λ n u ω ≤ C0 * δ u / (g n u + √(δ u))

/-- A power bound on the stability coefficient compares the scaled residual profile
with `n^ε*Φ^2/(g + Φ)`. -/
theorem stab_point {n C0 g Φ ε ε' : ℝ} (hn : 1 ≤ n) (hC0 : 0 ≤ C0) (hg : 0 ≤ g) (hΦ : 0 ≤ Φ)
    (hε' : 0 ≤ ε') (hεε : ε' ≤ ε / 2) (hC : C0 ≤ n ^ (ε / 2)) :
    C0 * (n ^ ε' * Φ ^ 2) / (g + √(n ^ ε' * Φ ^ 2)) ≤ n ^ ε * (Φ ^ 2 / (g + Φ)) := by
  have hn0 : 0 < n := lt_of_lt_of_le one_pos hn
  rcases hΦ.lt_or_eq with hΦp | hΦ0
  · have hsq : √(n ^ ε' * Φ ^ 2) = √(n ^ ε') * Φ := by
      rw [Real.sqrt_mul (Real.rpow_nonneg hn0.le _), Real.sqrt_sq hΦ]
    have h1 : 1 ≤ √(n ^ ε') := Real.one_le_sqrt.mpr (Real.one_le_rpow hn hε')
    have hden : g + Φ ≤ g + √(n ^ ε' * Φ ^ 2) := by
      rw [hsq]; nlinarith
    have hgp : 0 < g + Φ := by linarith
    have hnum : C0 * (n ^ ε' * Φ ^ 2) ≤ n ^ ε * Φ ^ 2 := by
      have e : n ^ ε = n ^ (ε / 2) * n ^ (ε / 2) := by
        rw [← Real.rpow_add hn0]; congr 1; ring
      have h2 : n ^ ε' ≤ n ^ (ε / 2) := Real.rpow_le_rpow_of_exponent_le hn hεε
      have h3 : C0 * n ^ ε' ≤ n ^ (ε / 2) * n ^ (ε / 2) :=
        mul_le_mul hC h2 (Real.rpow_nonneg hn0.le _) (Real.rpow_nonneg hn0.le _)
      rw [e, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h3 (sq_nonneg Φ)
    calc C0 * (n ^ ε' * Φ ^ 2) / (g + √(n ^ ε' * Φ ^ 2))
        ≤ C0 * (n ^ ε' * Φ ^ 2) / (g + Φ) :=
          div_le_div_of_nonneg_left (by positivity) hgp hden
      _ ≤ n ^ ε * Φ ^ 2 / (g + Φ) := div_le_div_of_nonneg_right hnum hgp.le
      _ = n ^ ε * (Φ ^ 2 / (g + Φ)) := by ring
  · subst hΦ0; simp

/-- Uniform stochastic residual bounds transfer through stability when the finite
segments have polynomial size and small powers of the profile are admissible. -/
theorem stab_transfer {L : ∀ n, U n → Finset (U n)} {Adm : ∀ n, (U n → ℝ) → Prop}
    {Λ Dl : ∀ n, U n → Ω n → ℝ} {g Φ : ∀ n, U n → ℝ} {C0 Cl : ℝ}
    (hS : GStab L Adm Λ Dl g C0) (hC0 : 0 ≤ C0)
    (hL : ∀ᶠ n : ℕ in atTop, ∀ u, ((L n u).card : ℝ) ≤ (n : ℝ) ^ Cl)
    (hg : ∀ n u, 0 ≤ g n u) (hΦ : ∀ n u, 0 ≤ Φ n u)
    (hAdm : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ᶠ n : ℕ in atTop, Adm n (fun w => (n : ℝ) ^ ε * Φ n w ^ 2))
    (hD : SDom μ Dl (fun n u _ => Φ n u ^ 2)) :
    SDom μ Λ (fun n u _ => Φ n u ^ 2 / (g n u + Φ n u)) := by
  intro ε hε D hD0
  obtain ⟨ε₀, hε₀, hA⟩ := hAdm
  obtain ⟨ε', hε', hε'1, hε'2⟩ : ∃ ε' : ℝ, 0 < ε' ∧ ε' ≤ ε / 2 ∧ ε' ≤ ε₀ :=
    ⟨min (ε / 2) ε₀, lt_min (half_pos hε) hε₀, min_le_left _ _, min_le_right _ _⟩
  filter_upwards [hS, hL, hA ε' hε' hε'2,
    hD ε' hε' (D + |Cl|) (by positivity), eventually_le_rpow C0 (half_pos hε),
    eventually_one_le_natCast] with n hSn hLn hAn hDn hC hn u
  calc (μ n).real {ω | (n : ℝ) ^ ε * (Φ n u ^ 2 / (g n u + Φ n u)) < Λ n u ω}
      ≤ (μ n).real (⋃ w ∈ L n u, {ω | (n : ℝ) ^ ε' * Φ n w ^ 2 < Dl n w ω}) := by
        refine measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)
        have hω' : (n : ℝ) ^ ε * (Φ n u ^ 2 / (g n u + Φ n u)) < Λ n u ω := hω
        by_contra hc
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hc
        have h1 : Λ n u ω ≤ C0 * ((n : ℝ) ^ ε' * Φ n u ^ 2) /
            (g n u + √((n : ℝ) ^ ε' * Φ n u ^ 2)) := hSn _ hAn u ω (fun w hw => hc w hw)
        have h2 := stab_point hn hC0 (hg n u) (hΦ n u) hε'.le hε'1 hC
        exact absurd (h1.trans h2) (not_le.mpr hω')
    _ ≤ ∑ w ∈ L n u, (μ n).real {ω | (n : ℝ) ^ ε' * Φ n w ^ 2 < Dl n w ω} :=
        measureReal_biUnion_finset_le (L n u)
          (fun w => {ω | (n : ℝ) ^ ε' * Φ n w ^ 2 < Dl n w ω})
    _ ≤ ∑ _w ∈ L n u, (n : ℝ) ^ (-(D + |Cl|)) := sum_le_sum fun w _ => hDn w
    _ = ((L n u).card : ℝ) * (n : ℝ) ^ (-(D + |Cl|)) := by simp
    _ ≤ (n : ℝ) ^ (-D) := card_mul_rpow_le hn (hLn u)

/-- `Φ²/(g + Φ) ≤ Φ`. -/
theorem sq_div_add_le {g Φ : ℝ} (hg : 0 ≤ g) (hΦ : 0 ≤ Φ) : Φ ^ 2 / (g + Φ) ≤ Φ := by
  rcases hΦ.lt_or_eq with h | h
  · rw [div_le_iff₀ (by linarith)]; nlinarith
  · subst h; simp

/-- Residual bounds and stability control the scalar error by `Φ^2/(g + Φ)`.
A scalar perturbation estimate and an observable inequality then give auxiliary
scalar and matrix observable errors of size `Φ`. -/
theorem self_improving_abstract {L : ∀ n, U n → Finset (U n)} {Adm : ∀ n, (U n → ℝ) → Prop}
    {Λ Dl Rq Qd : ∀ n, U n → Ω n → ℝ} {g Φ : ∀ n, U n → ℝ} {C0 Cl a CL c : ℝ}
    (hS : GStab L Adm Λ Dl g C0) (hC0 : 0 ≤ C0)
    (hL : ∀ᶠ n : ℕ in atTop, ∀ u, ((L n u).card : ℝ) ≤ (n : ℝ) ^ Cl)
    (hg : ∀ n u, 0 ≤ g n u) (hΦ : ∀ n u, 0 ≤ Φ n u)
    (hAdm : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ᶠ n : ℕ in atTop, Adm n (fun w => (n : ℝ) ^ ε * Φ n w ^ 2))
    (hD : SDom μ Dl (fun n u _ => Φ n u ^ 2)) (hRq : SDom μ Rq (fun n u _ => Φ n u ^ 2))
    (ha : 0 < a) (hCL : 0 ≤ CL)
    (hQ : ∀ n u ω, Λ n u ω ≤ a → Qd n u ω ≤ Rq n u ω + CL * Λ n u ω)
    (hc : 0 < c) (hsmall : ∀ᶠ n : ℕ in atTop, ∀ u, Φ n u ≤ (n : ℝ) ^ (-c))
    {V : ℕ → Type*} (π : ∀ n, V n → U n) {E Ups Jb : ∀ n, V n → Ω n → ℝ}
    (hE : ∀ n v ω, E n v ω ≤ Ups n v ω + (Qd n (π n v) ω + Λ n (π n v) ω) * Jb n v ω)
    (hUps : SDom μ Ups (fun n v _ => Φ n (π n v))) (hJb : SDom μ Jb (fun _ _ _ => 1))
    (hJb0 : ∀ n v ω, 0 ≤ Jb n v ω) :
    SDom μ Λ (fun n u _ => Φ n u ^ 2 / (g n u + Φ n u)) ∧
      SDom μ Qd (fun n u _ => Φ n u) ∧ SDom μ E (fun n v _ => Φ n (π n v)) := by
  have hΛ := stab_transfer hS hC0 hL hg hΦ hAdm hD
  have hΛΦ : SDom μ Λ (fun n u _ => Φ n u) :=
    hΛ.mono_right fun n u _ => sq_div_add_le (hg n u) (hΦ n u)
  have hsq : ∀ᶠ n : ℕ in atTop, ∀ u (_ : Ω n), Φ n u ^ 2 ≤ Φ n u := by
    filter_upwards [hsmall, eventually_one_le_natCast] with n h hn u _
    have h1 : Φ n u ≤ 1 :=
      (h u).trans (Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith))
    nlinarith [hΦ n u]
  have hRqΦ : SDom μ Rq (fun n u _ => Φ n u) := hRq.mono_right_ev hsq
  have h1 : SDom μ (fun n u ω => Rq n u ω + CL * Λ n u ω) (fun n u _ => Φ n u) := by
    have h2 := hRqΦ.add (hΛΦ.const_mul (fun n u _ => hΦ n u) CL hCL)
    refine SDom.of_const_mul 2 (fun n u _ => hΦ n u) (h2.mono_right fun n u _ => ?_)
    linarith
  have hψ : ∀ᶠ n : ℕ in atTop, ∀ u (_ : Ω n), (n : ℝ) ^ (c / 2) * Φ n u ≤ a := by
    filter_upwards [hsmall, eventually_le_rpow a⁻¹ (half_pos hc), eventually_natCast_pos]
      with n h hA h0 u _
    have hp : 0 < (n : ℝ) ^ (c / 2) := Real.rpow_pos_of_pos h0 _
    have e : (n : ℝ) ^ (c / 2) * (n : ℝ) ^ (-c) = ((n : ℝ) ^ (c / 2))⁻¹ := by
      rw [← Real.rpow_add h0, ← Real.rpow_neg h0.le]; congr 1; ring
    calc (n : ℝ) ^ (c / 2) * Φ n u ≤ (n : ℝ) ^ (c / 2) * (n : ℝ) ^ (-c) :=
          mul_le_mul_of_nonneg_left (h u) hp.le
      _ = ((n : ℝ) ^ (c / 2))⁻¹ := e
      _ ≤ a := by
          rw [inv_le_comm₀ hp ha]; exact hA
  have hQd : SDom μ Qd (fun n u _ => Φ n u) :=
    SDom.of_le_off h1 hΛΦ (half_pos hc) hψ fun n u ω hb => hQ n u ω hb
  refine ⟨hΛ, hQd, ?_⟩
  have hQπ : SDom μ (fun n v ω => Qd n (π n v) ω) (fun n v _ => Φ n (π n v)) := hQd.comp π
  have hΛπ : SDom μ (fun n v ω => Λ n (π n v) ω) (fun n v _ => Φ n (π n v)) := hΛΦ.comp π
  have hS2 := SDom.mul hJb0 (fun n v _ => by linarith [hΦ n (π n v)]) (hQπ.add hΛπ) hJb
  have hT := hUps.add hS2
  refine SDom.of_const_mul 3 (fun n v _ => hΦ n (π n v)) ((hT.mono_left hE).mono_right ?_)
  intro n v _
  linarith

end Transfer

/-! ### Admissible error profiles -/

section Admissible
variable {U : ℕ → Type*}

/-- An admissible profile lies between `n^(-2)` and `1/log n` and is nonincreasing
with height along each vertical line. -/
def AdmS (z : ∀ n, U n → ℂ) (n : ℕ) (δ : U n → ℝ) : Prop :=
  (∀ w, (n : ℝ) ^ (-2 : ℝ) ≤ δ w ∧ δ w ≤ (Real.log n)⁻¹) ∧
    ∀ w w', (z n w).re = (z n w').re → (z n w).im ≤ (z n w').im → δ w' ≤ δ w

theorem PhiT_nonneg (z : ∀ n, U n → ℂ) (im_m φ : ∀ n, U n → ℝ) (χ : ℕ → ℝ) (n : ℕ) (u : U n)
    (hφ : 0 ≤ φ n u) (hχ : 0 ≤ χ n) : 0 ≤ PhiT z im_m φ χ n u := by
  unfold PhiT rr
  have := Real.sqrt_nonneg (rho2 z im_m φ n u)
  positivity

/-- `ϱ_φ² ≤ Φ_φ²` (as `(1 + φ)³ ≥ 1` and `χ ≥ 0`). -/
theorem rho2_le_PhiT_sq (z : ∀ n, U n → ℂ) (im_m φ : ∀ n, U n → ℝ) (χ : ℕ → ℝ) (n : ℕ)
    (u : U n) (hφ : 0 ≤ φ n u) (hχ : 0 ≤ χ n) (hρ : 0 ≤ rho2 z im_m φ n u) :
    rho2 z im_m φ n u ≤ PhiT z im_m φ χ n u ^ 2 := by
  have hr : 0 ≤ rr z im_m φ n u := Real.sqrt_nonneg _
  have h1 : rr z im_m φ n u ≤ PhiT z im_m φ χ n u := by
    unfold PhiT
    have : 1 ≤ (1 + φ n u) ^ 3 := one_le_pow₀ (by linarith)
    nlinarith
  have h2 : rr z im_m φ n u ^ 2 = rho2 z im_m φ n u := Real.sq_sqrt hρ
  rw [← h2]
  exact pow_le_pow_left₀ hr h1 2

/-- `Φ_φ` is nonincreasing in `η` when `Im m/η` and `φ` are. -/
theorem PhiT_mono (z : ∀ n, U n → ℂ) (im_m φ : ∀ n, U n → ℝ) (χ : ℕ → ℝ) (n : ℕ) (w w' : U n)
    (hη : 0 < (z n w).im) (hle : (z n w).im ≤ (z n w').im)
    (hm : im_m n w' / (z n w').im ≤ im_m n w / (z n w).im) (hφ : φ n w' ≤ φ n w)
    (hφ0 : 0 ≤ φ n w') (hχ : 0 ≤ χ n) (hn : 0 ≤ (n : ℝ)) :
    PhiT z im_m φ χ n w' ≤ PhiT z im_m φ χ n w := by
  have hη' : 0 < (z n w').im := lt_of_lt_of_le hη hle
  have hq : φ n w' / (z n w').im ≤ φ n w / (z n w).im :=
    div_le_div₀ (hφ0.trans hφ) hφ hη hle
  have hr : rho2 z im_m φ n w' ≤ rho2 z im_m φ n w := by
    unfold rho2 nrho
    rw [add_div, add_div]
    exact mul_le_mul_of_nonneg_left (add_le_add hm hq) (inv_nonneg.mpr hn)
  have hs : rr z im_m φ n w' ≤ rr z im_m φ n w := Real.sqrt_le_sqrt hr
  unfold PhiT
  have h3 : (1 + φ n w') ^ 3 ≤ (1 + φ n w) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
  have h4 : 0 ≤ χ n + rr z im_m φ n w' := add_nonneg hχ (Real.sqrt_nonneg _)
  exact mul_le_mul h3 (add_le_add_right hs _) h4 (pow_nonneg (by linarith) 3)

theorem eventually_log_le_rpow {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, Real.log n ≤ (n : ℝ) ^ c := by
  have h := (isLittleO_log_rpow_atTop hc).bound one_pos
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_natCast_pos] with n hn h0
  simp only [Real.norm_eq_abs, one_mul] at hn
  calc Real.log n ≤ |Real.log n| := le_abs_self _
    _ ≤ |(n : ℝ) ^ c| := hn
    _ = (n : ℝ) ^ c := abs_of_nonneg (Real.rpow_nonneg h0.le _)

/-- Positive lower bounds, vertical monotonicity, and polynomial smallness of `PhiT`
make sufficiently small positive power multiples of its square admissible. -/
theorem adm_PhiT (z : ∀ n, U n → ℂ) (im_m φ : ∀ n, U n → ℝ) (χ : ℕ → ℝ) {cm c : ℝ}
    (hcm : 0 < cm) (hc : 0 < c) (him : ∀ n u, cm * (z n u).im ≤ im_m n u)
    (hη : ∀ n u, 0 < (z n u).im) (hφ0 : ∀ n u, 0 ≤ φ n u) (hχ : ∀ n, 0 ≤ χ n)
    (hmono : ∀ n w w', (z n w).re = (z n w').re → (z n w).im ≤ (z n w').im →
      im_m n w' / (z n w').im ≤ im_m n w / (z n w).im ∧ φ n w' ≤ φ n w)
    (hsmall : ∀ᶠ n : ℕ in atTop, ∀ u, PhiT z im_m φ χ n u ≤ (n : ℝ) ^ (-c)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ᶠ n : ℕ in atTop, AdmS z n (fun w => (n : ℝ) ^ ε * PhiT z im_m φ χ n w ^ 2) := by
  refine ⟨c, hc, fun ε hε hεc => ?_⟩
  filter_upwards [hsmall, eventually_log_le_rpow hc, eventually_le_rpow cm⁻¹ one_pos,
    eventually_ge_atTop 2] with n hs hlog hcn h2
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast h2
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hnε : 1 ≤ (n : ℝ) ^ ε := Real.one_le_rpow hn1 hε.le
  refine ⟨fun w => ⟨?_, ?_⟩, fun w w' hre hle => ?_⟩
  · -- lower bound: `Φ² ≥ ϱ² ≥ Im m/(nη) ≥ c_m/n ≥ n^{-2}`
    have hm0 : 0 ≤ im_m n w := le_trans (mul_nonneg hcm.le (hη n w).le) (him n w)
    have hρ0 : 0 ≤ rho2 z im_m φ n w := by
      unfold rho2 nrho
      have := hφ0 n w; have := hη n w; positivity
    have hρ : cm * (n : ℝ)⁻¹ ≤ rho2 z im_m φ n w := by
      unfold rho2 nrho
      rw [mul_comm cm]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hn0.le)
      rw [le_div_iff₀ (hη n w)]
      linarith [him n w, hφ0 n w]
    have hP := rho2_le_PhiT_sq z im_m φ χ n w (hφ0 n w) (hχ n) hρ0
    have hcn' : (n : ℝ) ^ (-2 : ℝ) ≤ cm * (n : ℝ)⁻¹ := by
      rw [Real.rpow_one] at hcn
      have h1 : 1 ≤ cm * n := by
        have := mul_le_mul_of_nonneg_left hcn hcm.le
        rwa [mul_inv_cancel₀ hcm.ne'] at this
      rw [Real.rpow_neg hn0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [show cm * (n : ℝ)⁻¹ = (cm * n) * ((n : ℝ) ^ 2)⁻¹ by field_simp]
      exact le_mul_of_one_le_left (by positivity) h1
    have hP0 : 0 ≤ PhiT z im_m φ χ n w ^ 2 := sq_nonneg _
    nlinarith
  · -- upper bound: `n^ε Φ² ≤ n^{ε - 2c} ≤ n^{-c} ≤ (log n)^{-1}`
    have hP0 := PhiT_nonneg z im_m φ χ n w (hφ0 n w) (hχ n)
    have h1 : PhiT z im_m φ χ n w ^ 2 ≤ ((n : ℝ) ^ (-c)) ^ 2 := pow_le_pow_left₀ hP0 (hs w) 2
    have e : (n : ℝ) ^ ε * ((n : ℝ) ^ (-c)) ^ 2 = (n : ℝ) ^ (ε - 2 * c) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]; congr 1; push_cast; ring
    have h3 : (n : ℝ) ^ (ε - 2 * c) ≤ (n : ℝ) ^ (-c) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have hl : 0 < Real.log n := Real.log_pos (by linarith)
    have h4 : (n : ℝ) ^ (-c) ≤ (Real.log n)⁻¹ := by
      rw [Real.rpow_neg hn0.le]; exact inv_anti₀ hl hlog
    calc (n : ℝ) ^ ε * PhiT z im_m φ χ n w ^ 2 ≤ (n : ℝ) ^ ε * ((n : ℝ) ^ (-c)) ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (n : ℝ) ^ (ε - 2 * c) := e
      _ ≤ (Real.log n)⁻¹ := h3.trans h4
  · obtain ⟨hm, hφ⟩ := hmono n w w' hre hle
    have h := PhiT_mono z im_m φ χ n w w' (hη n w) hle hm hφ (hφ0 n w') (hχ n) hn0.le
    have h0 := PhiT_nonneg z im_m φ χ n w' (hφ0 n w') (hχ n)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h 2) (by positivity)

end Admissible

/-! ### Square-root iteration -/

section Iteration

/-- The iteration `x_{t+1} ≤ C (a + √(x_t a))` gives
`x_t ≤ 4C² a · max(1, x_0/a)^{2^{-t}}`. -/
theorem iter_ratio {C a : ℝ} (hC : 1 ≤ C) (ha : 0 < a) (x : ℕ → ℝ)
    (hrec : ∀ t, x (t + 1) ≤ C * (a + √(x t * a))) :
    ∀ t, x t ≤ 4 * C ^ 2 * a * (max 1 (x 0 / a)) ^ ((1 / 2 : ℝ) ^ t) := by
  set M := max 1 (x 0 / a) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM0 : 0 < M := by linarith
  intro t
  induction t with
  | zero =>
    simp only [pow_zero, Real.rpow_one]
    have h1 : x 0 ≤ a * M := by
      have : x 0 / a ≤ M := le_max_right _ _
      rwa [div_le_iff₀ ha, mul_comm] at this
    have h2 : 1 ≤ 4 * C ^ 2 := by nlinarith
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 4 * C ^ 2 - 1) (by positivity : (0 : ℝ) ≤ a * M)]
  | succ t ih =>
    set s := (1 / 2 : ℝ) ^ t
    have hs : 0 ≤ s := by positivity
    have hP1 : 1 ≤ M ^ (s / 2) := Real.one_le_rpow hM1 (by positivity)
    have e1 : (1 / 2 : ℝ) ^ (t + 1) = s / 2 := by rw [pow_succ]; ring
    rw [e1]
    have hsq : √(x t * a) ≤ 2 * C * a * M ^ (s / 2) := by
      have h0 : x t * a ≤ (4 * C ^ 2 * a * M ^ s) * a := mul_le_mul_of_nonneg_right ih ha.le
      have e2 : (4 * C ^ 2 * a * M ^ s) * a = (2 * C * a * M ^ (s / 2)) ^ 2 := by
        have : M ^ s = (M ^ (s / 2)) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hM0.le]; norm_num
        rw [this]; ring
      rw [e2] at h0
      calc √(x t * a) ≤ √((2 * C * a * M ^ (s / 2)) ^ 2) := Real.sqrt_le_sqrt h0
        _ = 2 * C * a * M ^ (s / 2) := Real.sqrt_sq (by positivity)
    calc x (t + 1) ≤ C * (a + √(x t * a)) := hrec t
      _ ≤ C * (a + 2 * C * a * M ^ (s / 2)) := by gcongr
      _ ≤ 4 * C ^ 2 * a * M ^ (s / 2) := by
          have h3 : C * a ≤ C ^ 2 * a * M ^ (s / 2) := by
            have : C ≤ C ^ 2 := by nlinarith
            have : C ^ 2 * a ≤ C ^ 2 * a * M ^ (s / 2) := by
              have : 0 ≤ C ^ 2 * a := by positivity
              nlinarith
            nlinarith
          nlinarith

/-- A square-root recurrence with initial value at most one and scale at least `n^(-1/2)`
is bounded after `t` iterations by `4*C^2*a*n^((1/2)^(t+1))`. -/
theorem iter_rpow {C a n : ℝ} (hC : 1 ≤ C) (hn : 1 ≤ n) (ha : n ^ (-(1 / 2 : ℝ)) ≤ a)
    (x : ℕ → ℝ) (hx0 : x 0 ≤ 1)
    (hrec : ∀ t, x (t + 1) ≤ C * (a + √(x t * a))) :
    ∀ t, x t ≤ 4 * C ^ 2 * a * n ^ ((1 / 2 : ℝ) ^ (t + 1)) := by
  have hn0 : 0 < n := lt_of_lt_of_le one_pos hn
  have ha0 : 0 < a := lt_of_lt_of_le (Real.rpow_pos_of_pos hn0 _) ha
  intro t
  refine (iter_ratio hC ha0 x hrec t).trans ?_
  have hmax : max 1 (x 0 / a) ≤ n ^ (1 / 2 : ℝ) := by
    refine max_le (Real.one_le_rpow hn (by norm_num)) ?_
    have h1 : x 0 / a ≤ 1 / a := div_le_div_of_nonneg_right hx0 ha0.le
    have h2 : 1 / a ≤ n ^ (1 / 2 : ℝ) := by
      rw [div_le_iff₀ ha0]
      have e : n ^ (1 / 2 : ℝ) * n ^ (-(1 / 2 : ℝ)) = 1 := by
        rw [← Real.rpow_add hn0]; norm_num
      nlinarith [Real.rpow_pos_of_pos hn0 (1 / 2 : ℝ)]
    linarith
  have hs : 0 ≤ (1 / 2 : ℝ) ^ t := by positivity
  have h3 : (max 1 (x 0 / a)) ^ ((1 / 2 : ℝ) ^ t) ≤ (n ^ (1 / 2 : ℝ)) ^ ((1 / 2 : ℝ) ^ t) :=
    Real.rpow_le_rpow (by positivity) hmax hs
  have e : (n ^ (1 / 2 : ℝ)) ^ ((1 / 2 : ℝ) ^ t) = n ^ ((1 / 2 : ℝ) ^ (t + 1)) := by
    rw [← Real.rpow_mul hn0.le]; congr 1; rw [pow_succ]; ring
  rw [e] at h3
  have : 0 ≤ 4 * C ^ 2 * a := by positivity
  exact mul_le_mul_of_nonneg_left h3 this

/-- `√(x + y) ≤ √x + √y`. -/
theorem sqrt_add_le' {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : √(x + y) ≤ √x + √y := by
  rw [Real.sqrt_le_left (by positivity)]
  have := Real.sq_sqrt hx; have := Real.sq_sqrt hy
  nlinarith [Real.sqrt_nonneg x, Real.sqrt_nonneg y]

/-- The enlarged square-root control parameter is at most the original control parameter
plus the square root of its product with the error. -/
theorem rho_le_iter {m φ η n : ℝ} (hη : 0 < η) (hn : 0 < n) (hm : 0 ≤ m) (hφ : 0 ≤ φ) :
    √(n⁻¹ * ((m + φ) / η)) ≤
      (√(n⁻¹ * (m / η)) + (n * η)⁻¹) + √(φ * (√(n⁻¹ * (m / η)) + (n * η)⁻¹)) := by
  set Ψ := √(n⁻¹ * (m / η)) + (n * η)⁻¹
  have e : n⁻¹ * ((m + φ) / η) = n⁻¹ * (m / η) + φ * (n * η)⁻¹ := by
    field_simp
  have h1 : 0 ≤ n⁻¹ * (m / η) := by positivity
  have h2 : 0 ≤ φ * (n * η)⁻¹ := by positivity
  have h3 : φ * (n * η)⁻¹ ≤ φ * Ψ :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.sqrt_nonneg _)) hφ
  rw [e]
  calc √(n⁻¹ * (m / η) + φ * (n * η)⁻¹) ≤ √(n⁻¹ * (m / η)) + √(φ * (n * η)⁻¹) :=
        sqrt_add_le' h1 h2
    _ ≤ Ψ + √(φ * Ψ) := by
        gcongr
        exact le_add_of_nonneg_right (by positivity)

/-- If `m ≤ C*g`, then `(√(m*x) + x)^2/(g + √(m*x) + x) ≤ 2*(C+1)*x`. -/
theorem psi_sq_div_le {m g x C : ℝ} (hx : 0 < x) (hm : 0 ≤ m) (hg : 0 ≤ g) (hC : 0 ≤ C)
    (hmg : m ≤ C * g) :
    (√(m * x) + x) ^ 2 / (g + (√(m * x) + x)) ≤ 2 * (C + 1) * x := by
  set r := √(m * x)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = m * x := Real.sq_sqrt (by positivity)
  have hden : 0 < g + (r + x) := by linarith
  rw [div_le_iff₀ hden]
  have h1 : (r + x) ^ 2 ≤ 2 * (m * x) + 2 * x ^ 2 := by nlinarith [sq_nonneg (r - x)]
  have h2 : m * x ≤ C * g * x := mul_le_mul_of_nonneg_right hmg hx.le
  nlinarith [mul_nonneg hC (mul_nonneg hx.le hr), mul_nonneg hx.le hg, mul_nonneg hx.le hr,
    mul_nonneg (mul_nonneg hC hx.le) hr]

end Iteration


end AnisotropicLocalLaws
