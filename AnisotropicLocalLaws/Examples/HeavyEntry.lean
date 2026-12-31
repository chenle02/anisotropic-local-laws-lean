import AnisotropicLocalLaws.Examples.TailMoments

/-! # Normalized truncations of a heavy-tailed law

`HeavyLaw` describes a symmetric law of variance one with two-sided polynomial tail bounds.
`exG` truncates and normalizes a sample from that law at cutoff `n^(2/ν + δ)`.
`HeavyLaw.entryC1` gives its mean, variance, and fourth-moment bound.
`HeavyLaw.moment_growth` proves divergence of rescaled moments of order at least `ν`.
-/

open MeasureTheory Filter Finset ProbabilityTheory
open scoped BigOperators Topology

namespace AnisotropicLocalLaws

/-- A probability law symmetric about zero, with second moment one,
exponent `ν > 4`, and two-sided tail bounds `c s^(-ν) ≤ P(|x| > s) ≤ C s^(-ν)`
for `s ≥ 1`, with `c > 0`. -/
structure HeavyLaw (ρ : Measure ℝ) (ν c C : ℝ) : Prop where
  prob : IsProbabilityMeasure ρ
  symm : ρ.map (fun x => -x) = ρ
  var : ∫ x, x ^ 2 ∂ρ = 1
  nu : 4 < ν
  c_pos : 0 < c
  lower : ∀ s : ℝ, 1 ≤ s → c * s ^ (-ν) ≤ ρ.real {x | s < |x|}
  upper : ∀ s : ℝ, 1 ≤ s → ρ.real {x | s < |x|} ≤ C * s ^ (-ν)

/-! ### The truncation `x 1(|x| ≤ t)` -/

theorem cutE_sq_le (t x : ℝ) : cutE t x ^ 2 ≤ x ^ 2 := by
  unfold cutE; split_ifs
  · exact le_rfl
  · rw [zero_pow (by norm_num)]; positivity

theorem cutE_neg (t x : ℝ) : cutE t (-x) = -cutE t x := by
  unfold cutE; rw [abs_neg]; split_ifs
  · rfl
  · exact neg_zero.symm

theorem cutE_of_le {t x : ℝ} (h : |x| ≤ t) : cutE t x = x := by
  unfold cutE; rw [ite_eq_left h]

theorem integrable_cutE_pow (ρ : Measure ℝ) [IsFiniteMeasure ρ] {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    Integrable (fun x => cutE t x ^ k) ρ :=
  Integrable.of_bound ((cutE_measurable t).pow_const k).aestronglyMeasurable (t ^ k)
    (Eventually.of_forall fun x => by
      show ‖cutE t x ^ k‖ ≤ t ^ k
      rw [norm_pow, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_cutE_le ht x) k)

/-- The integral of an odd function against a symmetric law is `0`. -/
theorem integral_eq_zero_of_odd {ρ : Measure ℝ} (hs : ρ.map (fun x => -x) = ρ) {f : ℝ → ℝ}
    (hf : Measurable f) (hodd : ∀ x, f (-x) = -f x) : ∫ x, f x ∂ρ = 0 := by
  have h1 := integral_map (μ := ρ) (φ := fun x : ℝ => -x) continuous_neg.measurable.aemeasurable
    (f := f) hf.aestronglyMeasurable
  rw [hs] at h1
  have h2 : ∫ x, f (-x) ∂ρ = -∫ x, f x ∂ρ := by
    rw [← integral_neg]
    exact integral_congr_ae (Eventually.of_forall hodd)
  linarith

/-! ### The cutoff, the normalization and the entry -/

/-- The cutoff `n^(2/ν + δ)`. -/
noncomputable def exK (ν δ : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ (2 / ν + δ)

/-- The truncated second moment `E[y² 1(|y| ≤ K)]`. -/
noncomputable def exS2 (ρ : Measure ℝ) (K : ℝ) : ℝ := ∫ x, cutE K x ^ 2 ∂ρ

/-- The normalized truncated entry `n^(-1/2) s_n⁻¹ x 1(|x| ≤ K)`,
where `K = n^(2/ν + δ)` and `s_n²` is the truncated second moment. -/
noncomputable def exG (ρ : Measure ℝ) (ν δ : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (√(n : ℝ))⁻¹ * ((√(exS2 ρ (exK ν δ n)))⁻¹ * cutE (exK ν δ n) x)

/-- The fourth-moment constant `4 E y⁴`. -/
noncomputable def exC4 (ρ : Measure ℝ) : ℝ := 4 * ∫ x, x ^ 4 ∂ρ

theorem exK_nonneg (ν δ : ℝ) (n : ℕ) : 0 ≤ exK ν δ n :=
  Real.rpow_nonneg (Nat.cast_nonneg n) _

theorem one_le_exK {ν δ : ℝ} (he : 0 ≤ 2 / ν + δ) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ exK ν δ n :=
  Real.one_le_rpow (by exact_mod_cast hn) he

theorem tendsto_exK {ν δ : ℝ} (he : 0 < 2 / ν + δ) : Tendsto (exK ν δ) atTop atTop := by
  show Tendsto (fun n : ℕ => (n : ℝ) ^ (2 / ν + δ)) atTop atTop
  exact (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop

/-- The identity `n^(-1/2) K = n^(-1/2 + 2/ν + δ)` for positive `n`. -/
theorem inv_sqrt_mul_exK {ν δ : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    (√(n : ℝ))⁻¹ * exK ν δ n = (n : ℝ) ^ (-(1 / 2 : ℝ) + 2 / ν + δ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold exK
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hn0.le, ← Real.rpow_add hn0]
  congr 1
  ring

/-- The cutoff written as `n^(1/2 - ε)` with `ε = 1/2 - 2/ν - δ`. -/
theorem exK_eq (ν δ : ℝ) (n : ℕ) : exK ν δ n = (n : ℝ) ^ (1 / 2 - (1 / 2 - 2 / ν - δ)) := by
  unfold exK
  congr 1
  ring

theorem measurable_exG (ρ : Measure ℝ) (ν δ : ℝ) (n : ℕ) : Measurable (exG ρ ν δ n) := by
  show Measurable fun x =>
    (√(n : ℝ))⁻¹ * ((√(exS2 ρ (exK ν δ n)))⁻¹ * cutE (exK ν δ n) x)
  exact ((cutE_measurable _).const_mul _).const_mul _

/-- `√n z = s_n^{-1} y 1(|y| ≤ K)`. -/
theorem sqrt_mul_exG (ρ : Measure ℝ) (ν δ : ℝ) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    √(n : ℝ) * exG ρ ν δ n x = (√(exS2 ρ (exK ν δ n)))⁻¹ * cutE (exK ν δ n) x := by
  have h : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
  unfold exG
  rw [← mul_assoc, mul_inv_cancel₀ h, one_mul]

/-- The deterministic bound `|z| ≤ 2 n^{-1/2+2/ν+δ}`, valid as soon as `s_n² ≥ 1/2`. -/
theorem abs_exG_le {ρ : Measure ℝ} {ν δ : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hs : 1 / 2 ≤ exS2 ρ (exK ν δ n)) (x : ℝ) :
    |exG ρ ν δ n x| ≤ 2 * (n : ℝ) ^ (-(1 / 2 : ℝ) + 2 / ν + δ) := by
  have h1 : (1 / 2 : ℝ) ≤ √(exS2 ρ (exK ν δ n)) := by
    have h := Real.sqrt_le_sqrt (show ((1 : ℝ) / 2) ^ 2 ≤ exS2 ρ (exK ν δ n) by
      linarith [show ((1 : ℝ) / 2) ^ 2 = 1 / 4 by norm_num])
    rwa [Real.sqrt_sq (by norm_num)] at h
  have h0 : 0 < √(exS2 ρ (exK ν δ n)) := by linarith
  have h2 : (√(exS2 ρ (exK ν δ n)))⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ h0 two_pos]; linarith
  have h3 : 0 ≤ (√(exS2 ρ (exK ν δ n)))⁻¹ := inv_nonneg.mpr h0.le
  have h4 : 0 ≤ (√(n : ℝ))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have h5 := abs_cutE_le (exK_nonneg ν δ n) x
  have h6 : (√(exS2 ρ (exK ν δ n)))⁻¹ * |cutE (exK ν δ n) x| ≤ 2 * exK ν δ n :=
    mul_le_mul h2 h5 (abs_nonneg _) two_pos.le
  calc |exG ρ ν δ n x|
      = (√(n : ℝ))⁻¹ * ((√(exS2 ρ (exK ν δ n)))⁻¹ * |cutE (exK ν δ n) x|) := by
        unfold exG; rw [abs_mul, abs_mul, abs_of_nonneg h4, abs_of_nonneg h3]
    _ ≤ (√(n : ℝ))⁻¹ * (2 * exK ν δ n) := mul_le_mul_of_nonneg_left h6 h4
    _ = 2 * ((√(n : ℝ))⁻¹ * exK ν δ n) := by ring
    _ = 2 * (n : ℝ) ^ (-(1 / 2 : ℝ) + 2 / ν + δ) := by rw [inv_sqrt_mul_exK hn]

section Law
variable {ρ : Measure ℝ} {ν c C : ℝ}

theorem HeavyLaw.nu_pos (H : HeavyLaw ρ ν c C) : 0 < ν := by linarith [H.nu]

theorem HeavyLaw.C_pos (H : HeavyLaw ρ ν c C) : 0 < C := by
  have h1 := H.lower 1 le_rfl
  have h2 := H.upper 1 le_rfl
  rw [Real.one_rpow] at h1 h2
  linarith [H.c_pos]

theorem HeavyLaw.int_sq (H : HeavyLaw ρ ν c C) : Integrable (fun x : ℝ => x ^ 2) ρ := by
  by_contra h
  have h0 : ∫ x, x ^ 2 ∂ρ = 0 := integral_undef h
  rw [H.var] at h0
  exact one_ne_zero h0

/-- `E y⁴ < ∞`, since `ν > 4`. -/
theorem HeavyLaw.int_pow4 (H : HeavyLaw ρ ν c C) : Integrable (fun x : ℝ => x ^ 4) ρ := by
  have := H.prob
  have h := integrable_abs_pow_of_tail_one (ρ := ρ) (C := C) (q := ν) (k := 4)
    (by exact_mod_cast H.nu) H.upper
  have e : (fun x : ℝ => |x| ^ 4) = fun x => x ^ 4 := by
    funext x; exact Even.pow_abs ⟨2, rfl⟩ x
  rwa [e] at h

theorem HeavyLaw.exS2_le_one (H : HeavyLaw ρ ν c C) (K : ℝ) : exS2 ρ K ≤ 1 := by
  have hi : Integrable (fun x => cutE K x ^ 2) ρ :=
    H.int_sq.mono' ((cutE_measurable K).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        show ‖cutE K x ^ 2‖ ≤ x ^ 2
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact cutE_sq_le K x)
  have h : ∫ x, cutE K x ^ 2 ∂ρ ≤ ∫ x, x ^ 2 ∂ρ :=
    integral_mono hi H.int_sq fun x => cutE_sq_le K x
  rw [H.var] at h
  exact h

/-- `s_n² → 1`. -/
theorem HeavyLaw.tendsto_exS2 (H : HeavyLaw ρ ν c C) {δ : ℝ} (he : 0 < 2 / ν + δ) :
    Tendsto (fun n : ℕ => exS2 ρ (exK ν δ n)) atTop (𝓝 1) := by
  have h := tendsto_integral_of_dominated_convergence (μ := ρ)
    (F := fun (n : ℕ) (x : ℝ) => cutE (exK ν δ n) x ^ 2) (f := fun x : ℝ => x ^ 2)
    (fun x => x ^ 2)
    (fun n => ((cutE_measurable _).pow_const 2).aestronglyMeasurable) H.int_sq
    (fun n => Eventually.of_forall fun x => by
      show ‖cutE (exK ν δ n) x ^ 2‖ ≤ x ^ 2
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact cutE_sq_le _ x)
    (Eventually.of_forall fun x => by
      have hx : ∀ᶠ n : ℕ in atTop, |x| ≤ exK ν δ n := (tendsto_exK he).eventually_ge_atTop |x|
      have hE : (fun _ : ℕ => x ^ 2) =ᶠ[atTop] fun n : ℕ => cutE (exK ν δ n) x ^ 2 :=
        hx.mono fun n hn => by
          show x ^ 2 = cutE (exK ν δ n) x ^ 2
          rw [cutE_of_le hn]
      exact Tendsto.congr' hE tendsto_const_nhds)
  rw [H.var] at h
  exact h

/-- `s_n² ≥ 1/2` for all large `n`. -/
theorem HeavyLaw.eventually_exS2 (H : HeavyLaw ρ ν c C) {δ : ℝ} (he : 0 < 2 / ν + δ) :
    ∀ᶠ n : ℕ in atTop, 1 / 2 ≤ exS2 ρ (exK ν δ n) :=
  (H.tendsto_exS2 he).eventually (eventually_ge_nhds (by norm_num))

/-! ### Mean, variance, and fourth moment -/

theorem HeavyLaw.entryC1_scaled (H : HeavyLaw ρ ν c C) {n : ℕ} {K a : ℝ} (hK : 0 ≤ K)
    (ha2 : a ^ 2 * exS2 ρ K = (n : ℝ)⁻¹) (ha4 : a ^ 4 ≤ 4 / (n : ℝ) ^ 2) :
    NormalizedEntry ρ (fun x => a * cutE K x) n (exC4 ρ) := by
  have := H.prob
  have hm : Measurable fun x => a * cutE K x := (cutE_measurable K).const_mul a
  have e2 : ∀ x, (a * cutE K x) ^ 2 = a ^ 2 * cutE K x ^ 2 := fun x => by ring
  have e4 : ∀ x, (a * cutE K x) ^ 4 = a ^ 4 * cutE K x ^ 4 := fun x => by ring
  have hi4 : Integrable (fun x => cutE K x ^ 4) ρ := integrable_cutE_pow ρ hK 4
  have h4 : ∫ x, cutE K x ^ 4 ∂ρ ≤ ∫ x, x ^ 4 ∂ρ :=
    integral_mono hi4 H.int_pow4 fun x => cutE_pow_four_le K x
  have h40 : 0 ≤ ∫ x, cutE K x ^ 4 ∂ρ := integral_nonneg fun x => by positivity
  refine ⟨hm, ?_, ?_, ?_, ?_⟩
  · simp only [e4]; exact hi4.const_mul _
  · rw [integral_const_mul, integral_eq_zero_of_odd H.symm (cutE_measurable K) (cutE_neg K),
      mul_zero]
  · simp only [e2]; rw [integral_const_mul]; exact ha2
  · simp only [e4]; rw [integral_const_mul]
    show a ^ 4 * ∫ x, cutE K x ^ 4 ∂ρ ≤ 4 * (∫ x, x ^ 4 ∂ρ) / (n : ℝ) ^ 2
    calc a ^ 4 * ∫ x, cutE K x ^ 4 ∂ρ ≤ 4 / (n : ℝ) ^ 2 * ∫ x, x ^ 4 ∂ρ :=
          mul_le_mul ha4 h4 h40 (by positivity)
      _ = 4 * (∫ x, x ^ 4 ∂ρ) / (n : ℝ) ^ 2 := by ring

/-- For a nonnegative cutoff with truncated second moment at least `1/2`,
the normalized entry is centered, has second moment `1/n`, and fourth moment
at most `4 E y⁴ / n²`. -/
theorem HeavyLaw.entryC1_cut (H : HeavyLaw ρ ν c C) (n : ℕ) {K : ℝ} (hK : 0 ≤ K)
    (hs : 1 / 2 ≤ exS2 ρ K) :
    NormalizedEntry ρ (fun x => (√(n : ℝ))⁻¹ * ((√(exS2 ρ K))⁻¹ * cutE K x)) n (exC4 ρ) := by
  have hs0 : 0 < exS2 ρ K := by linarith
  have ha : ((√(n : ℝ))⁻¹ * (√(exS2 ρ K))⁻¹) ^ 2 = (n : ℝ)⁻¹ * (exS2 ρ K)⁻¹ := by
    rw [mul_pow, inv_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt hs0.le]
  have hinv : (exS2 ρ K)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hs0 two_pos]; linarith
  have hinv0 : 0 ≤ (exS2 ρ K)⁻¹ := inv_nonneg.mpr hs0.le
  have h1 : ((exS2 ρ K)⁻¹) ^ 2 ≤ 4 := by nlinarith
  have e : ((√(n : ℝ))⁻¹ * (√(exS2 ρ K))⁻¹) ^ 4 = ((n : ℝ)⁻¹) ^ 2 * ((exS2 ρ K)⁻¹) ^ 2 := by
    rw [← mul_pow, ← ha]; ring
  have h4 : ((√(n : ℝ))⁻¹ * (√(exS2 ρ K))⁻¹) ^ 4 ≤ 4 / (n : ℝ) ^ 2 := by
    rw [e]
    calc ((n : ℝ)⁻¹) ^ 2 * ((exS2 ρ K)⁻¹) ^ 2 ≤ ((n : ℝ)⁻¹) ^ 2 * 4 :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = 4 / (n : ℝ) ^ 2 := by ring
  have h := H.entryC1_scaled (n := n) (a := (√(n : ℝ))⁻¹ * (√(exS2 ρ K))⁻¹) hK
    (by rw [ha, mul_assoc, inv_mul_cancel₀ hs0.ne', mul_one]) h4
  have e' : (fun x => (√(n : ℝ))⁻¹ * ((√(exS2 ρ K))⁻¹ * cutE K x)) =
      fun x => (√(n : ℝ))⁻¹ * (√(exS2 ρ K))⁻¹ * cutE K x := by
    funext x; rw [mul_assoc]
  rw [e']; exact h

/-- When the truncated second moment is at least `1/2`, the entry `exG`
is centered, has second moment `1/n`, and fourth moment at most `4 E y⁴ / n²`. -/
theorem HeavyLaw.entryC1 (H : HeavyLaw ρ ν c C) {δ : ℝ} {n : ℕ}
    (hs : 1 / 2 ≤ exS2 ρ (exK ν δ n)) : NormalizedEntry ρ (exG ρ ν δ n) n (exC4 ρ) :=
  H.entryC1_cut n (exK_nonneg ν δ n) hs

/-- The fourth-moment constant `4 E y⁴` is positive. -/
theorem HeavyLaw.exC4_pos (H : HeavyLaw ρ ν c C) : 0 < exC4 ρ := by
  have := H.prob
  have hi : Integrable (fun x : ℝ => 2 * x ^ 2 - 1) ρ :=
    (H.int_sq.const_mul 2).sub (integrable_const 1)
  have h : ∫ x, (2 * x ^ 2 - 1) ∂ρ ≤ ∫ x, x ^ 4 ∂ρ :=
    integral_mono hi H.int_pow4 fun x => by
      show 2 * x ^ 2 - 1 ≤ x ^ 4
      nlinarith [sq_nonneg (x ^ 2 - 1)]
  rw [integral_sub (H.int_sq.const_mul 2) (integrable_const 1), integral_const_mul, H.var,
    integral_const, probReal_univ, one_smul] at h
  unfold exC4
  linarith

/-! ### Growth of the moments of order `k ≥ ν` -/

theorem HeavyLaw.exists_ratio (H : HeavyLaw ρ ν c C) :
    ∃ M : ℝ, 1 ≤ M ∧ C * M ^ (-ν) ≤ c / 2 := by
  have hC := H.C_pos
  have hC' : C ≠ 0 := hC.ne'
  have h1 : ∀ᶠ M : ℝ in atTop, M ^ (-ν) ≤ c / (2 * C) :=
    (tendsto_rpow_neg_atTop H.nu_pos).eventually
      (eventually_le_nhds (div_pos H.c_pos (mul_pos two_pos hC)))
  obtain ⟨M, hM, hM1⟩ := (h1.and (eventually_ge_atTop 1)).exists
  refine ⟨M, hM1, ?_⟩
  calc C * M ^ (-ν) ≤ C * (c / (2 * C)) := mul_le_mul_of_nonneg_left hM hC.le
    _ = c / 2 := by field_simp

theorem cutMom_mono {ν T T' : ℝ} (h : T ≤ T') (x : ℝ) : cutMom ν T x ≤ cutMom ν T' x := by
  unfold cutMom
  by_cases h1 : 1 < |x| ∧ |x| ≤ T
  · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, h1.2.trans h⟩]
  · rw [ite_eq_right h1]
    split_ifs
    · exact Real.rpow_nonneg (abs_nonneg x) _
    · exact le_rfl

theorem measurable_moment (ρ : Measure ℝ) (ν δ k : ℝ) (n : ℕ) :
    Measurable fun x => |√(n : ℝ) * exG ρ ν δ n x| ^ k :=
  (continuous_abs.measurable.comp ((measurable_exG ρ ν δ n).const_mul _)).pow_const k

theorem integrable_moment (ρ : Measure ℝ) [IsFiniteMeasure ρ] (ν δ : ℝ) {k : ℝ} (hk : 0 ≤ k)
    (n : ℕ) : Integrable (fun x => |√(n : ℝ) * exG ρ ν δ n x| ^ k) ρ := by
  refine Integrable.of_bound (measurable_moment ρ ν δ k n).aestronglyMeasurable
    ((√(n : ℝ) * ((√(n : ℝ))⁻¹ * ((√(exS2 ρ (exK ν δ n)))⁻¹ * exK ν δ n))) ^ k)
    (Eventually.of_forall fun x => ?_)
  show ‖|√(n : ℝ) * exG ρ ν δ n x| ^ k‖ ≤
    (√(n : ℝ) * ((√(n : ℝ))⁻¹ * ((√(exS2 ρ (exK ν δ n)))⁻¹ * exK ν δ n))) ^ k
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  refine Real.rpow_le_rpow (abs_nonneg _) ?_ hk
  have h3 : 0 ≤ (√(exS2 ρ (exK ν δ n)))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have h4 : 0 ≤ (√(n : ℝ))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have h5 := abs_cutE_le (exK_nonneg ν δ n) x
  unfold exG
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg (n : ℝ)), abs_of_nonneg h4,
    abs_of_nonneg h3]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 h3) h4) (Real.sqrt_nonneg _)

/-- `|y|^ν 1(1 < |y| ≤ K) ≤ |√n z|^k` for `k ≥ ν`, when `0 < s_n² ≤ 1`. -/
theorem cutMom_le_moment {ρ : Measure ℝ} {ν δ k : ℝ} (hν : 0 ≤ ν) (hk : ν ≤ k) {n : ℕ}
    (hn : 1 ≤ n) (hs0 : 0 < exS2 ρ (exK ν δ n)) (hs1 : exS2 ρ (exK ν δ n) ≤ 1) (x : ℝ) :
    cutMom ν (exK ν δ n) x ≤ |√(n : ℝ) * exG ρ ν δ n x| ^ k := by
  rw [sqrt_mul_exG ρ ν δ hn]
  unfold cutMom
  split_ifs with h
  · have h0 : 0 < √(exS2 ρ (exK ν δ n)) := Real.sqrt_pos.mpr hs0
    have h1 : √(exS2 ρ (exK ν δ n)) ≤ 1 := Real.sqrt_le_one.mpr hs1
    have h2 : 1 ≤ (√(exS2 ρ (exK ν δ n)))⁻¹ := (one_le_inv₀ h0).mpr h1
    have h3 : |x| ≤ |(√(exS2 ρ (exK ν δ n)))⁻¹ * cutE (exK ν δ n) x| := by
      rw [cutE_of_le h.2, abs_mul, abs_of_nonneg (inv_nonneg.mpr h0.le)]
      exact le_mul_of_one_le_left (abs_nonneg x) h2
    calc |x| ^ ν ≤ |x| ^ k := Real.rpow_le_rpow_of_exponent_le h.1.le hk
      _ ≤ |(√(exS2 ρ (exK ν δ n)))⁻¹ * cutE (exK ν δ n) x| ^ k :=
          Real.rpow_le_rpow (abs_nonneg x) h3 (hν.trans hk)
  · exact Real.rpow_nonneg (abs_nonneg _) _

/-- For `δ > 0`, every rescaled absolute moment of real order `k ≥ ν`
eventually exceeds any prescribed real bound. -/
theorem HeavyLaw.moment_growth (H : HeavyLaw ρ ν c C) {δ : ℝ} (hδ : 0 < δ) {k : ℝ}
    (hk : ν ≤ k) (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, B ≤ ∫ x, |√(n : ℝ) * exG ρ ν δ n x| ^ k ∂ρ := by
  have := H.prob
  have hν := H.nu_pos
  have he : 0 < 2 / ν + δ := add_pos (div_pos two_pos hν) hδ
  obtain ⟨M, hM1, hM⟩ := H.exists_ratio
  obtain ⟨J, hJ⟩ := exists_nat_ge (2 * B / c)
  have hB : B ≤ c / 2 * J := by
    rw [div_le_iff₀ H.c_pos] at hJ
    linarith
  filter_upwards [H.eventually_exS2 he, (tendsto_exK he).eventually_ge_atTop (M ^ J),
    eventually_ge_atTop 1] with n hs hKn hn
  have h1 := cutMom_growth ρ hν.le hM1 hM H.lower H.upper J
  have h2 : ∫ x, cutMom ν (M ^ J) x ∂ρ ≤ ∫ x, cutMom ν (exK ν δ n) x ∂ρ :=
    integral_mono (cutMom_integrable ρ hν.le (pow_nonneg (by linarith) J))
      (cutMom_integrable ρ hν.le (exK_nonneg ν δ n)) fun x => cutMom_mono hKn x
  have h3 : ∫ x, cutMom ν (exK ν δ n) x ∂ρ ≤ ∫ x, |√(n : ℝ) * exG ρ ν δ n x| ^ k ∂ρ :=
    integral_mono (cutMom_integrable ρ hν.le (exK_nonneg ν δ n))
      (integrable_moment ρ ν δ (hν.le.trans hk) n) fun x =>
        cutMom_le_moment hν.le hk hn (by linarith) (H.exS2_le_one _) x
  linarith

end Law

end AnisotropicLocalLaws
