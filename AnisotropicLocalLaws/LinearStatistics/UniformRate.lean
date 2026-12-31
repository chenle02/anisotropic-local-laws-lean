import AnisotropicLocalLaws.LocalLaw.ModelClass

/-! # Linear-statistics rates uniform over models

`lowConst` gives a smaller positive bulk regularity function at positive arguments.
`lss_rate_guarded` gives uniform rates for the stated restricted constants.
`lss_rate_uniform` gives one high probability event for every test function,
with a threshold uniform over models with regular edges and bulk components.
`lss_rate_sdom_uniform` states the corresponding individual probability bounds.
-/

open MeasureTheory Filter Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

/-! ### A smaller positive function -/

/-- `min{c(t), t/2}` where `c(t) > 0`, and `t/2` elsewhere. -/
noncomputable def lowConst (c : ℝ → ℝ) (t : ℝ) : ℝ := if 0 < c t then min (c t) (t / 2) else t / 2

/-- `lowConst c` is positive at positive arguments. -/
theorem lowConst_pos {c : ℝ → ℝ} {t : ℝ} (ht : 0 < t) : 0 < lowConst c t := by
  unfold lowConst
  split_ifs with h
  · exact lt_min h (half_pos ht)
  · exact half_pos ht

/-- `lowConst c t ≤ t/2`. -/
theorem lowConst_le_half (c : ℝ → ℝ) (t : ℝ) : lowConst c t ≤ t / 2 := by
  unfold lowConst
  split_ifs with h
  · exact min_le_right _ _
  · exact le_rfl

/-- `lowConst c t ≤ c t` where `c t > 0`. -/
theorem lowConst_le {c : ℝ → ℝ} {t : ℝ} (h : 0 < c t) : lowConst c t ≤ c t := by
  unfold lowConst
  split_ifs
  exact min_le_left _ _

/-! ### Uniform linear-statistics bounds -/

/-- In the stated ranges of the standing and bulk regularity constants, spectral
confinement and the two linear-statistics bounds hold with uniform high probability
over models with regular edges and bulk components, simultaneously for every test function. -/
theorem lss_rate_guarded {τ₀ C4 cχ τ δ K : ℝ} {r : ℝ → ℝ → ℕ} {c : ℝ → ℝ} (h0 : 0 < τ₀)
    (h02 : τ₀ ≤ 1 / 2) (hC4 : 1 ≤ C4) (hc : 0 < cχ) (hc2 : cχ ≤ 1 / 2) (hτ : 0 < τ)
    (hτ2 : τ ≤ 1 / 2) (hcp : ∀ t, 0 < t → 0 < c t) (hcl : ∀ t, 0 < t → c t ≤ t / 2)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    UWHP.{u} (fun n M => ModelAt M τ₀ C4 cχ r ∧
        (1 ≤ n → (∀ e : Bool × Fin (detN M.B M.A), ∃ he,
            IsRegularEdge M.B M.A τ (endPt (detL M.B M.A) (detR M.B M.A) e) he) ∧
          ∀ k, RegBulk M.B M.A (detL M.B M.A k) (detR M.B M.A k) τ c))
      (fun n M => {ω |
        (∀ j, lssEig (M.B + (M.Z ω)ᵀ * M.A * M.Z ω) j ∈
          Metric.thickening δ (detLaw M.B M.A).support) ∧
        ∀ f : ℝ → ℝ, LssClass (detLaw M.B M.A).support δ K f →
          |∑ j, f (lssEig (M.B + (M.Z ω)ᵀ * M.A * M.Z ω) j) -
            M.p * ∫ x, f x ∂(detLaw M.B M.A)| ≤ (n : ℝ) ^ ε ∧
          |∫ x, f x ∂(EmpiricalMeasure.empiricalMeasure
              (lssEig (M.B + (M.Z ω)ᵀ * M.A * M.Z ω))) -
            ∫ x, f x ∂(detLaw M.B M.A)| ≤ (n : ℝ) ^ ε / n}) :=
  (uwhp_iff fun n => ⟨colModel n (2 * n), colModel_two_modelAt h0 h02 hC4 hc hc2 r n,
    fun hn => ⟨colModel_two_edges hn hτ2,
      fun k => (colModel_two_bulk hn (by linarith) k).mono_const hcp hcl⟩⟩).mpr fun s hs =>
      eventual_lss_rate
        (modelSeq_of_modelAt h0 (by linarith) (by linarith) hc fun n => (hs n).1) hτ le_rfl
        (fun n hn => ((hs n).2 hn).1) (fun n hn => ((hs n).2 hn).2) hδ hδ1 ε hε

/-- With fixed standing constants and a common bulk regularity function, one size
threshold gives, for every model with regular edges and bulk components, a failure bound
n⁻ᴰ for spectral confinement and both error bounds simultaneously over the test class. -/
theorem lss_rate_uniform {τ₀ C4 cχ τ δ K : ℝ} {r : ℝ → ℝ → ℕ} {c : ℝ → ℝ} (h0 : 0 < τ₀)
    (hc : 0 < cχ) (hτ : 0 < τ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, ModelAt M τ₀ C4 cχ r →
      (∀ e : Bool × Fin (detN M.B M.A), ∃ he,
        IsRegularEdge M.B M.A τ (endPt (detL M.B M.A) (detR M.B M.A) e) he) →
      (∀ k, RegBulk M.B M.A (detL M.B M.A k) (detR M.B M.A k) τ c) →
      M.μ.real {ω |
        (∀ j, lssEig (M.B + (M.Z ω)ᵀ * M.A * M.Z ω) j ∈
          Metric.thickening δ (detLaw M.B M.A).support) ∧
        ∀ f : ℝ → ℝ, LssClass (detLaw M.B M.A).support δ K f →
          |∑ j, f (lssEig (M.B + (M.Z ω)ᵀ * M.A * M.Z ω) j) -
            M.p * ∫ x, f x ∂(detLaw M.B M.A)| ≤ (n : ℝ) ^ ε ∧
          |∫ x, f x ∂(EmpiricalMeasure.empiricalMeasure
              (lssEig (M.B + (M.Z ω)ᵀ * M.A * M.Z ω))) -
            ∫ x, f x ∂(detLaw M.B M.A)| ≤ (n : ℝ) ^ ε / n}ᶜ ≤ (n : ℝ) ^ (-D) := by
  have key := lss_rate_guarded.{u} (τ₀ := min τ₀ (1 / 2)) (C4 := max C4 1)
    (cχ := min cχ (1 / 2)) (τ := min τ (1 / 2)) (δ := δ) (K := K) (r := r) (c := lowConst c)
    (lt_min h0 (by norm_num)) (min_le_right _ _) (le_max_right _ _) (lt_min hc (by norm_num))
    (min_le_right _ _) (lt_min hτ (by norm_num)) (min_le_right _ _) (fun _ ht => lowConst_pos ht)
    (fun t _ => lowConst_le_half c t) hδ hδ1 hε D hD
  filter_upwards [key, eventually_ge_atTop 1] with n hn hn1 M HM hR hb
  exact hn M ⟨HM.relax hn1 (lt_min h0 (by norm_num)) (min_le_left _ _) (le_max_left _ _)
    (min_le_left _ _), fun _ => ⟨fun e => (hR e).imp fun _ h => h.mono_tau (min_le_left _ _),
      fun k => ((hb k).mono_tau (min_le_left _ _)).mono_const (fun _ ht => lowConst_pos ht)
        fun t ht => lowConst_le ((hb k).pos t ht)⟩⟩

/-- Uniformly over models with regular edges and bulk components and over the test
class, the centered sum and empirical integral have probability bounds at scales one
and 1/n respectively. -/
theorem lss_rate_sdom_uniform {τ₀ C4 cχ τ δ K : ℝ} {r : ℝ → ℝ → ℕ} {c : ℝ → ℝ} (h0 : 0 < τ₀)
    (hc : 0 < cχ) (hτ : 0 < τ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, ModelAt M τ₀ C4 cχ r →
      (∀ e : Bool × Fin (detN M.B M.A), ∃ he,
        IsRegularEdge M.B M.A τ (endPt (detL M.B M.A) (detR M.B M.A) e) he) →
      (∀ k, RegBulk M.B M.A (detL M.B M.A k) (detR M.B M.A k) τ c) →
      ∀ f : ℝ → ℝ, LssClass (detLaw M.B M.A).support δ K f →
        M.μ.real {ω | (n : ℝ) ^ ε * 1 <
          |∑ j, f (lssEig (M.B + (M.Z ω)ᵀ * M.A * M.Z ω) j) -
            M.p * ∫ x, f x ∂(detLaw M.B M.A)|} ≤ (n : ℝ) ^ (-D) ∧
        M.μ.real {ω | (n : ℝ) ^ ε * (n : ℝ)⁻¹ <
          |∫ x, f x ∂(EmpiricalMeasure.empiricalMeasure
              (lssEig (M.B + (M.Z ω)ᵀ * M.A * M.Z ω))) -
            ∫ x, f x ∂(detLaw M.B M.A)|} ≤ (n : ℝ) ^ (-D) := by
  filter_upwards [lss_rate_uniform (C4 := C4) (r := r) (c := c) (K := K) h0 hc hτ hδ hδ1 hε hD]
    with n hn M HM hR hb f hf
  have h := hn M HM hR hb
  constructor
  · refine le_trans (measureReal_mono ?_) h
    intro ω hω hin
    rw [mem_ofPred_eq, mul_one] at hω
    exact absurd (hin.2 f hf).1 (not_le.mpr hω)
  · refine le_trans (measureReal_mono ?_) h
    intro ω hω hin
    rw [mem_ofPred_eq, ← div_eq_mul_inv] at hω
    exact absurd (hin.2 f hf).2 (not_le.mpr hω)

end AnisotropicLocalLaws
