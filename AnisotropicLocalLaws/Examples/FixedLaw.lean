import AnisotropicLocalLaws.Examples.TailMoments
import AnisotropicLocalLaws.LocalLaw.ExteriorAnisotropic

/-! # Fixed rescaled entry laws

`fixed_tail` shows that a fixed law of the rescaled entries has tails below every power
under the stochastic support assumption and an eventual positive column count.
`fixed_moments` proves finiteness of all its moments.
`fixed_support` and `ModelSeq.fixed_law` give the support scale `n^(-1/2)`.
-/

open MeasureTheory Filter Finset ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

section Fixed
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {p : ℕ → ℕ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χ : ℕ → ℝ} {cχ : ℝ} {ρ : Measure ℝ}

omit [∀ n, IsProbabilityMeasure (μ n)] in
theorem aemeasurable_sqrt_mul (hmeas : ∀ n a b, AEMeasurable (fun ω => Z n ω a b) (μ n)) (n : ℕ)
    (a : Fin n) (b : Fin (p n)) : AEMeasurable (fun ω => √(n : ℝ) * Z n ω a b) (μ n) :=
  (hmeas n a b).const_mul _

/-- The stochastic support bound implies `ρ(|x| > √n) ≤ n^(-D)` eventually
for the common law of the rescaled entries, for every `D > 0`. -/
theorem fixed_tail_seq (S : EntryTailControl μ p Z χ cχ) (hp0 : ∀ᶠ n in atTop, 0 < p n)
    (hmeas : ∀ n a b, AEMeasurable (fun ω => Z n ω a b) (μ n))
    (hlaw : ∀ n a b, (μ n).map (fun ω => √(n : ℝ) * Z n ω a b) = ρ) {D : ℝ} (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ρ.real {x | √(n : ℝ) < |x|} ≤ (n : ℝ) ^ (-D) := by
  filter_upwards [S.supp cχ S.c_pos D hD, hp0, eventually_ge_atTop 1] with n hn hpn hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn0
  let a : Fin n := ⟨0, hn1⟩
  let b : Fin (p n) := ⟨0, hpn⟩
  have h1 : ρ.real {x | √(n : ℝ) < |x|} =
      (μ n).real ((fun ω => √(n : ℝ) * Z n ω a b) ⁻¹' {x | √(n : ℝ) < |x|}) := by
    rw [← hlaw n a b, map_measureReal_apply_of_aemeasurable (aemeasurable_sqrt_mul hmeas n a b)
      (measurableSet_abs_gt _)]
  have hsub : (fun ω => √(n : ℝ) * Z n ω a b) ⁻¹' {x | √(n : ℝ) < |x|} ⊆
      {ω | (n : ℝ) ^ cχ * χ n < maxE (Z n ω)} := by
    intro ω hω
    have h2 : √(n : ℝ) < |√(n : ℝ) * Z n ω a b| := hω
    rw [abs_mul, abs_of_nonneg hsq.le] at h2
    have h3 : 1 < |Z n ω a b| := by
      by_contra hc
      have h4 := mul_le_mul_of_nonneg_left (not_lt.mp hc) hsq.le
      linarith
    have h4 : (n : ℝ) ^ cχ * χ n ≤ 1 := by
      calc (n : ℝ) ^ cχ * χ n ≤ (n : ℝ) ^ cχ * (n : ℝ) ^ (-cχ) :=
            mul_le_mul_of_nonneg_left (S.high n) (Real.rpow_nonneg hn0.le _)
        _ = 1 := by rw [← Real.rpow_add hn0, add_neg_cancel, Real.rpow_zero]
    show (n : ℝ) ^ cχ * χ n < maxE (Z n ω)
    exact lt_of_le_of_lt h4 (lt_of_lt_of_le h3 (abs_le_maxE (Z n ω) a b))
  calc ρ.real {x | √(n : ℝ) < |x|}
      = (μ n).real ((fun ω => √(n : ℝ) * Z n ω a b) ⁻¹' {x | √(n : ℝ) < |x|}) := h1
    _ ≤ (μ n).real {ω | (n : ℝ) ^ cχ * χ n < maxE (Z n ω)} := measureReal_mono hsub
    _ ≤ (n : ℝ) ^ (-D) := hn ()

variable [IsProbabilityMeasure ρ]

/-- For the fixed law of the rescaled entries, the stochastic support
assumption and an eventual positive column count give tails below every power. -/
theorem fixed_tail (S : EntryTailControl μ p Z χ cχ) (hp0 : ∀ᶠ n in atTop, 0 < p n)
    (hmeas : ∀ n a b, AEMeasurable (fun ω => Z n ω a b) (μ n))
    (hlaw : ∀ n a b, (μ n).map (fun ω => √(n : ℝ) * Z n ω a b) = ρ) {D : ℝ} (hD : 0 < D) :
    ∀ᶠ t : ℝ in atTop, ρ.real {x | t < |x|} ≤ t ^ (-D) := by
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.mp (fixed_tail_seq S hp0 hmeas hlaw hD)
  filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_ge_atTop (√(n₁ : ℝ))] with t ht2 htn
  have ht0 : 0 < t := by linarith
  have hfl : ((⌊t ^ 2⌋₊ : ℕ) : ℝ) ≤ t ^ 2 := Nat.floor_le (by positivity)
  have hlt : t ^ 2 < (⌊t ^ 2⌋₊ : ℕ) + 1 := Nat.lt_floor_add_one _
  have hnn₁ : n₁ ≤ ⌊t ^ 2⌋₊ := by
    refine Nat.le_floor ?_
    have h1 := Real.sq_sqrt (Nat.cast_nonneg n₁ : (0 : ℝ) ≤ n₁)
    nlinarith [Real.sqrt_nonneg (n₁ : ℝ)]
  have hnt : t ≤ (⌊t ^ 2⌋₊ : ℕ) := by nlinarith
  have hsq : √((⌊t ^ 2⌋₊ : ℕ) : ℝ) ≤ t := Real.sqrt_le_iff.mpr ⟨ht0.le, hfl⟩
  calc ρ.real {x | t < |x|} ≤ ρ.real {x | √((⌊t ^ 2⌋₊ : ℕ) : ℝ) < |x|} :=
        measureReal_mono fun x hx => lt_of_le_of_lt hsq hx
    _ ≤ ((⌊t ^ 2⌋₊ : ℕ) : ℝ) ^ (-D) := hn₁ _ hnn₁
    _ ≤ t ^ (-D) := Real.rpow_le_rpow_of_nonpos ht0 hnt (by linarith)

/-- Every absolute integer moment of the common rescaled entry law is finite
under the stochastic support assumption and an eventual positive column count. -/
theorem fixed_moments (S : EntryTailControl μ p Z χ cχ) (hp0 : ∀ᶠ n in atTop, 0 < p n)
    (hmeas : ∀ n a b, AEMeasurable (fun ω => Z n ω a b) (μ n))
    (hlaw : ∀ n a b, (μ n).map (fun ω => √(n : ℝ) * Z n ω a b) = ρ) (k : ℕ) :
    Integrable (fun x : ℝ => |x| ^ k) ρ :=
  integrable_abs_pow_of_tail (C := 1) (q := k + 1) (by linarith)
    ((fixed_tail S hp0 hmeas hlaw (D := k + 1) (by positivity)).mono fun t ht => by
      rwa [one_mul])

/-- A common rescaled entry law, a stochastic support bound, an eventual
positive column count, and a linear upper column bound give support scale `n^(-1/2)`. -/
theorem fixed_support {K : ℝ} (S : EntryTailControl μ p Z χ cχ) (hp0 : ∀ᶠ n in atTop, 0 < p n)
    (hp : ∀ n : ℕ, (p n : ℝ) ≤ K * n)
    (hmeas : ∀ n a b, AEMeasurable (fun ω => Z n ω a b) (μ n))
    (hlaw : ∀ n a b, (μ n).map (fun ω => √(n : ℝ) * Z n ω a b) = ρ) :
    EntryTailControl μ p Z (fun n => (n : ℝ) ^ (-(1 / 2 : ℝ))) (1 / 2) := by
  have hm : ∀ k : ℕ, Measurable fun x : ℝ => |x| ^ k := fun k =>
    (continuous_abs.pow k).measurable
  have hae := aemeasurable_sqrt_mul hmeas
  refine EntryTailControl.of_moments hp (fun k => ∫ x, |x| ^ k ∂ρ) (fun k n a b => ?_) fun k n a b => ?_
  · have hi : Integrable (fun x : ℝ => |x| ^ k)
        ((μ n).map fun ω => √(n : ℝ) * Z n ω a b) := by
      rw [hlaw n a b]; exact fixed_moments S hp0 hmeas hlaw k
    exact (integrable_map_measure (hm k).aestronglyMeasurable (hae n a b)).mp hi
  · have e : ∫ ω, |√(n : ℝ) * Z n ω a b| ^ k ∂(μ n) = ∫ x, |x| ^ k ∂ρ := by
      rw [← hlaw n a b, integral_map (hae n a b) (hm k).aestronglyMeasurable]
    exact e.le

/-- A fixed rescaled entry law under the stated support and dimension bounds
has tails below every power, all absolute integer moments finite, and
stochastic support scale `n^(-1/2)`. -/
theorem fixed_law_support {K : ℝ} (S : EntryTailControl μ p Z χ cχ) (hp0 : ∀ᶠ n in atTop, 0 < p n)
    (hp : ∀ n : ℕ, (p n : ℝ) ≤ K * n)
    (hmeas : ∀ n a b, AEMeasurable (fun ω => Z n ω a b) (μ n))
    (hlaw : ∀ n a b, (μ n).map (fun ω => √(n : ℝ) * Z n ω a b) = ρ) :
    (∀ D : ℝ, 0 < D → ∀ᶠ t : ℝ in atTop, ρ.real {x | t < |x|} ≤ t ^ (-D)) ∧
      (∀ k : ℕ, Integrable (fun x : ℝ => |x| ^ k) ρ) ∧
      EntryTailControl μ p Z (fun n => (n : ℝ) ^ (-(1 / 2 : ℝ))) (1 / 2) :=
  ⟨fun _ hD => fixed_tail S hp0 hmeas hlaw hD, fixed_moments S hp0 hmeas hlaw,
    fixed_support S hp0 hp hmeas hlaw⟩

end Fixed

/-- For a model sequence with a common law of the rescaled entries,
the standing assumptions hold with support scale `n^(-1/2)` and exponent `1/2`. -/
theorem ModelSeq.fixed_law {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
    {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
    {χ : ℕ → ℝ} {τ₀ C4 cχ : ℝ} {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (H : ModelSeq μ p B A Z χ τ₀ C4 cχ)
    (hlaw : ∀ n a b, (μ n).map (fun ω => √(n : ℝ) * Z n ω a b) = ρ) :
    ModelSeq μ p B A Z (fun n => (n : ℝ) ^ (-(1 / 2 : ℝ))) τ₀ C4 (1 / 2) :=
  ⟨H.tau_pos, H.tau_lt, H.C4_pos, H.symm_B, H.symm_A, H.c1, H.norm_A_low, H.norm_A, H.norm_B,
    H.aspect_low, H.aspect,
    fixed_support H.c4 (eventually_pos_of_aspect H.tau_pos H.aspect_low) H.aspect
      (fun n a b => ((H.c1 n).entry a b).meas.aemeasurable) hlaw⟩

end AnisotropicLocalLaws
