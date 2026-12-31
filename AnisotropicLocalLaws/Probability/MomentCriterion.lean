import AnisotropicLocalLaws.Probability.StochasticDomination

/-! # Uniform moment criteria for stochastic domination

`moment_criterion_eventual` deduces stochastic domination from uniform even-moment bounds.
`moment_criterion_max_eventual` applies this criterion to a polynomially sized finite maximum.
`moment_max_empty` gives the value zero for a maximum over an empty label type.
-/

open MeasureTheory Filter Set Topology
open scoped BigOperators

namespace AnisotropicLocalLaws

universe u v
variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)]
  {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
  {U : ℕ → Type v}

/-- Uniform even-moment bounds imply stochastic domination when each positive
even power is integrable at all sufficiently large sizes, uniformly in the labels. -/
theorem moment_criterion_eventual {Y : ∀ n, U n → Ω n → ℂ} {ψ : ∀ n, U n → ℝ} (hψ : ∀ n u, 0 ≤ ψ n u)
    (hint : ∀ k : ℕ, 1 ≤ k → ∀ᶠ n : ℕ in atTop, ∀ u, Integrable (fun ω => ‖Y n u ω‖ ^ (2 * k)) (μ n))
    (hmom : ∀ k : ℕ, 1 ≤ k →
      DDom (fun n u => ∫ ω, ‖Y n u ω‖ ^ (2 * k) ∂(μ n)) (fun n u => ψ n u ^ (2 * k))) :
    ODom μ Y (fun n u _ => ψ n u) := by
  intro ε hε D hD
  obtain ⟨k, hk⟩ := exists_nat_gt ((D + 1) / (2 * ε))
  have hk0 : 1 ≤ k := by
    have h1 : (0 : ℝ) < k := lt_trans (by positivity) hk
    exact_mod_cast h1
  have hkD : D + 1 ≤ 2 * k * ε := by
    have := (div_lt_iff₀ (by positivity : (0:ℝ) < 2 * ε)).mp hk
    linarith
  filter_upwards [hmom k hk0 1 one_pos, hint k hk0, eventually_one_le_natCast] with n h1 hi hn u
  have h0 : (0 : ℝ) < n := lt_of_lt_of_le one_pos hn
  have hm := h1 u
  simp only [Real.rpow_one] at hm
  rcases (hψ n u).eq_or_lt with hz | hpos
  · -- `ψ = 0`: the moment vanishes and `Y = 0` almost surely
    have hzero : ∫ ω, ‖Y n u ω‖ ^ (2 * k) ∂(μ n) = 0 := by
      refine le_antisymm ?_ (integral_nonneg fun ω => by positivity)
      rwa [← hz, zero_pow (by omega), mul_zero] at hm
    have hae := (integral_eq_zero_iff_of_nonneg (fun ω => by positivity) (hi u)).mp hzero
    have hnull : (μ n) {ω | (n : ℝ) ^ ε * ψ n u < ‖Y n u ω‖} = 0 := by
      refine measure_mono_null (fun ω hω => ?_) (ae_iff.mp hae)
      simp only [Set.mem_ofPred_eq, ← hz, mul_zero] at hω
      exact (pow_pos hω _).ne'
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
    positivity
  · set c := (n : ℝ) ^ ε * ψ n u with hc
    have hc0 : 0 < c := by positivity
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ n)
      (Eventually.of_forall fun ω => pow_nonneg (norm_nonneg (Y n u ω)) (2 * k))
      (hi u) (c ^ (2 * k))
    have hsub : (μ n).real {ω | c < ‖Y n u ω‖} ≤
        (μ n).real {ω | c ^ (2 * k) ≤ ‖Y n u ω‖ ^ (2 * k)} :=
      measureReal_mono fun ω hω => pow_le_pow_left₀ hc0.le (le_of_lt hω) _
    have hcp : 0 < c ^ (2 * k) := pow_pos hc0 _
    have h5 : c ^ (2 * k) * (μ n).real {ω | c < ‖Y n u ω‖} ≤ n * ψ n u ^ (2 * k) :=
      (mul_le_mul_of_nonneg_left hsub hcp.le).trans (hmarkov.trans hm)
    have h6 : (n : ℝ) * ψ n u ^ (2 * k) ≤ c ^ (2 * k) * (n : ℝ) ^ (-D) := by
      have e1 : c ^ (2 * k) = (n : ℝ) ^ (2 * k * ε) * ψ n u ^ (2 * k) := by
        rw [hc, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ε), ← Real.rpow_mul h0.le]
        congr 2; push_cast; ring
      have e2 : (n : ℝ) ≤ (n : ℝ) ^ (2 * k * ε) * (n : ℝ) ^ (-D) := by
        rw [← Real.rpow_add h0]
        calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn (by linarith)
      rw [e1]
      nlinarith [mul_le_mul_of_nonneg_right e2 (pow_nonneg hpos.le (2 * k))]
    exact le_of_mul_le_mul_left (h5.trans h6) hcp

/-- Uniform even-moment bounds and eventual integrability imply stochastic
domination of the maximum over polynomially many labels. -/
theorem moment_criterion_max_eventual {W : ℕ → Type*} [∀ n, Finite (W n)]
    {Y : ∀ n, W n → Ω n → ℂ} {ψ : ℕ → ℝ} (hψ : ∀ n, 0 ≤ ψ n) (C : ℝ)
    (hW : ∀ᶠ n : ℕ in atTop, (Nat.card (W n) : ℝ) ≤ (n : ℝ) ^ C)
    (hint : ∀ k : ℕ, 1 ≤ k → ∀ᶠ n : ℕ in atTop, ∀ u,
      Integrable (fun ω => ‖Y n u ω‖ ^ (2 * k)) (μ n))
    (hmom : ∀ k : ℕ, 1 ≤ k →
      DDom (fun n u => ∫ ω, ‖Y n u ω‖ ^ (2 * k) ∂(μ n)) (fun n _ => ψ n ^ (2 * k))) :
    SDom μ (U := fun _ => Unit) (fun n _ ω => ⨆ u, ‖Y n u ω‖) (fun n _ _ => ψ n) :=
  SDom.iSup (ψ := fun n _ => ψ n) (fun n _ => hψ n) C hW
    (moment_criterion_eventual (ψ := fun n _ => ψ n) (fun n _ => hψ n) hint hmom)

/-- The real supremum of the norms is zero when the label type is empty. -/
theorem moment_max_empty {W : Type*} [IsEmpty W] (Y : W → ℂ) :
    (⨆ u, ‖Y u‖) = 0 := Real.iSup_of_isEmpty _

end AnisotropicLocalLaws
