import AnisotropicLocalLaws.LocalLaw.FullSpectrum

/-! # Uniform spectral exclusion and covariance bounds

`ModelAt.mono_consts` and its entry-only counterpart relax moment and decay constants.
`fixed_distance_class` gives spectral exclusion uniformly over the standing model class.
`compressed_covariance_class` bounds compressed covariance eigenvalues from below.
`fixed_distance_uniform_AB` gives a common threshold over deterministic matrices for one sequence.
-/

open MeasureTheory Filter Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

section Class
variable {n : ℕ} {M : RowModel.{u} n} {τ₀ C4 cχ C4' cχ' τ' θ₀ : ℝ} {r : ℝ → ℝ → ℕ}

/-- At a positive size, the standing assumptions persist with a larger fourth moment
constant and a smaller support decay exponent. -/
theorem ModelAt.mono_consts (H : ModelAt M τ₀ C4 cχ r) (hn : 1 ≤ n) (hC : C4 ≤ C4')
    (hc : cχ' ≤ cχ) : ModelAt M τ₀ C4' cχ' r :=
  ⟨H.symm_B, H.symm_A, H.meas, H.int4, H.mean, H.var,
    fun a b => (H.fourth a b).trans (div_le_div_of_nonneg_right hC (sq_nonneg _)), H.indep,
    H.ident, H.norm_A_low, H.norm_A, H.norm_B, H.aspect_low, H.aspect, H.chi_low,
    H.chi_high.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (neg_le_neg hc)),
    H.supp⟩

/-- At a positive size, the entry, aspect ratio and tail assumptions persist with
a larger fourth moment constant and a smaller support decay exponent. -/
theorem ModelZ.mono_consts (H : ModelZ M τ₀ C4 cχ r) (hn : 1 ≤ n) (hC : C4 ≤ C4')
    (hc : cχ' ≤ cχ) : ModelZ M τ₀ C4' cχ' r :=
  ⟨H.meas, H.int4, H.mean, H.var,
    fun a b => (H.fourth a b).trans (div_le_div_of_nonneg_right hC (sq_nonneg _)), H.indep,
    H.ident, H.aspect_low, H.aspect, H.chi_low,
    H.chi_high.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (neg_le_neg hc)),
    H.supp⟩

/-- Under fixed standing parameters, all models satisfy spectral exclusion at fixed
positive distance from the deterministic support with a common probability threshold. -/
theorem fixed_distance_class (r : ℝ → ℝ → ℕ) (h0 : 0 < τ₀) (h01 : τ₀ < 1) (hc : 0 < cχ)
    (h' : 0 < τ') (h1' : τ' < 1) :
    UWHP.{u} (fun _ M => ModelAt M τ₀ C4 cχ r) (distEvent τ') := by
  have hT : 1 ≤ τ₀⁻¹ := (one_le_inv₀ h0).mpr h01.le
  have hK1 : 1 ≤ τ₀⁻¹ + τ₀⁻¹ * (covCZ τ₀ + 1) ^ 2 := by
    have : 0 ≤ τ₀⁻¹ * (covCZ τ₀ + 1) ^ 2 := by positivity
    linarith
  have t0 : 0 < (τ₀⁻¹ + τ₀⁻¹ * (covCZ τ₀ + 1) ^ 2)⁻¹ := inv_pos.mpr (by linarith)
  have t1 : (τ₀⁻¹ + τ₀⁻¹ * (covCZ τ₀ + 1) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hK1
  have hC : (1 : ℝ) ≤ max C4 1 := le_max_right _ _
  have hm0 : 0 < min cχ (1 / 2) := lt_min hc (by norm_num)
  have hcomp : CompInput.{u} τ₀ (max C4 1) (min cχ (1 / 2)) r
      (τ₀⁻¹ + τ₀⁻¹ * (covCZ τ₀ + 1) ^ 2)⁻¹ τ' (max 1 (2 * √(16 * max C4 1)))
      (min cχ (1 / 2) / 4) :=
    compInput_of_green h0 h01 (by linarith) hm0 t0 t1 h' h1' (by linarith) (by linarith)
      (greenAux_of_lemma comparisonLemma (by linarith) (by linarith) h' h1')
  have key := fixed_distance_uniform h0 h01.le hC hm0 (min_le_right _ _) t0 t1 h' h1'.le
    (zero_le_one.trans (le_max_left _ _)) (by linarith) (by linarith) (by rw [inv_inv]) hcomp
  intro D hD
  filter_upwards [key D hD, eventually_ge_atTop 1] with n hn hn1 M H
  exact hn M (H.mono_consts hn1 (le_max_left _ _) (min_le_left _ _))

/-- Under fixed entry, aspect ratio and tail parameters, a common size threshold gives
`λ_min(UᵀZPZᵀU) ≥ τ₀θ₀²/20` with failure probability at most n^{-D}
for all orthonormal U and projections P with the specified rank excess. -/
theorem compressed_covariance_class (r : ℝ → ℝ → ℕ) (h0 : 0 < τ₀) (h01 : τ₀ ≤ 1) (hc : 0 < cχ)
    (hθ : 0 < θ₀) (hθ1 : θ₀ ≤ 1) {D : ℝ} (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, ModelZ M τ₀ C4 cχ r →
      ∀ (m : ℕ) (U : Matrix (Fin n) (Fin m) ℝ) (P : Matrix (Fin M.p) (Fin M.p) ℝ), 1 ≤ m →
        Uᵀ * U = 1 → Pᵀ = P → P * P = P → θ₀ * n ≤ (P.rank : ℝ) - m →
        M.μ.real {ω | ∀ x ∈ spectrum ℝ (Uᵀ * M.Z ω * P * (M.Z ω)ᵀ * U), covLam τ₀ θ₀ ≤ x}ᶜ ≤
          (n : ℝ) ^ (-D) := by
  obtain ⟨t0, t1⟩ := covTau_mem h0 h01
  have hl : 0 < covLam τ₀ θ₀ := by unfold covLam; positivity
  have hl1 : covLam τ₀ θ₀ < 1 := by
    have h1 : θ₀ ^ 2 ≤ 1 := pow_le_one₀ hθ.le hθ1
    have h2 : τ₀ * θ₀ ^ 2 ≤ 1 := (mul_le_of_le_one_right h0.le h1).trans h01
    unfold covLam
    linarith
  have hC : (1 : ℝ) ≤ max C4 1 := le_max_right _ _
  have hm0 : 0 < min cχ (1 / 2) := lt_min hc (by norm_num)
  have hcomp : CompInput.{u} (τ₀ / 2) (max C4 1) (min cχ (1 / 2) / 2) (covThr τ₀ r) (covTau τ₀)
      (covLam τ₀ θ₀) (max 1 (2 * √(16 * max C4 1))) (min cχ (1 / 2) / 8) :=
    compInput_of_green (by linarith) (by linarith) (by linarith) (by linarith) t0 t1 hl hl1
      (by linarith) (by linarith)
      (greenAux_of_lemma comparisonLemma (by linarith) (by linarith) hl hl1)
  filter_upwards [compressed_covariance h0 h01 hC hm0 (min_le_right _ _) hθ hθ1 t0 t1
    (zero_le_one.trans (le_max_left _ _)) (by linarith) (by linarith) (by rw [covTau, inv_inv])
    hcomp hD, eventually_ge_atTop 1] with n hn hn1 M H
  exact hn M (H.mono_consts hn1 (le_max_left _ _) (min_le_left _ _))

end Class

section Seq
variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χ : ℕ → ℝ} {τ₀ C4 cχ τ' θ₀ : ℝ}

/-- For a model sequence and fixed positive separation, one threshold bounds the spectral
exclusion failure probability for every symmetric A' and B' satisfying the stated norm bounds. -/
theorem fixed_distance_uniform_AB (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (h' : 0 < τ')
    (h1' : τ' < 1) {D : ℝ} (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ (A' : Matrix (Fin n) (Fin n) ℝ)
      (B' : Matrix (Fin (p n)) (Fin (p n)) ℝ), A'ᵀ = A' → B'ᵀ = B' → τ₀ ≤ ‖cx A'‖ →
      ‖cx A'‖ ≤ τ₀⁻¹ → ‖cx B'‖ ≤ τ₀⁻¹ →
      (μ n).real {ω | ∀ x ∈ spectrum ℝ ((Z n ω)ᵀ * A' * Z n ω + B'),
        Metric.infDist x (detLaw B' A').support < τ'}ᶜ ≤ (n : ℝ) ^ (-D) := by
  obtain ⟨r, hr⟩ := H.exists_modelAt
  filter_upwards [fixed_distance_class (C4 := max C4 1) r H.tau_pos H.tau_lt H.c4.c_pos h' h1' D hD]
    with n hn A' B' hA hB hA1 hA2 hB2
  exact hn (RowModel.mk (n := n) (Ω n) (μ n) (p n) B' A' (Z n) (χ n))
    ⟨hB, hA, (hr n).meas, (hr n).int4, (hr n).mean, (hr n).var, (hr n).fourth, (hr n).indep,
      (hr n).ident, fun _ => hA1, hA2, hB2, (hr n).aspect_low, (hr n).aspect, (hr n).chi_low,
      (hr n).chi_high, (hr n).supp⟩

end Seq

end AnisotropicLocalLaws
