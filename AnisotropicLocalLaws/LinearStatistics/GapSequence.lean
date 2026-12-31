import AnisotropicLocalLaws.LinearStatistics.GapProbability

/-! # Simultaneous eigenvalue counts for a model sequence

`gap_count_seq_without_regularity` controls the centered eigenvalue count above
every real cut at a fixed positive distance from the deterministic support.
For each positive ε the error is at most nᵋ on one high probability event.
-/

open MeasureTheory Filter Set Metric
open scoped Matrix Matrix.Norms.L2Operator Topology BigOperators

universe u

namespace AnisotropicLocalLaws

/-- Under the standing assumptions, one high probability event bounds the centered
number of eigenvalues above every cut at distance at least δ from the support by nᵋ. -/
theorem gap_count_seq_without_regularity
    {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
    {A : ∀ n, Matrix (Fin n) (Fin n) ℝ}
    {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ} {χ : ℕ → ℝ}
    {τ₀ C4 cχ δ : ℝ} (H : ModelSeq μ p B A Z χ τ₀ C4 cχ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    WHP μ fun n => {ω | ∀ E : ℝ,
      δ ≤ Metric.infDist E (detLaw (B n) (A n)).support →
      |((Finset.univ.filter fun j => E < lssEig
          (B n + (Z n ω)ᵀ * A n * Z n ω) j).card : ℝ) -
        p n * (detLaw (B n) (A n)).real (Set.Ioi E)| ≤ (n : ℝ) ^ ε} := by
  have hC0 : 0 ≤ lssC0 τ₀ := by unfold lssC0; positivity
  let τ : ℝ := min (1 / 4) (lssC0 τ₀ + 2)⁻¹
  have hτ : 0 < τ := lt_min (by norm_num) (inv_pos.mpr (by linarith))
  have hτ2 : τ ≤ 1 / 2 := (min_le_left _ _).trans (by norm_num)
  have hτC : lssC0 τ₀ + 1 ≤ τ⁻¹ := by
    calc
      _ ≤ lssC0 τ₀ + 2 := by linarith
      _ = ((lssC0 τ₀ + 2)⁻¹)⁻¹ := (inv_inv _).symm
      _ ≤ τ⁻¹ := inv_anti₀ hτ (min_le_right _ _)
  obtain ⟨r, hr⟩ := H.exists_modelAt
  refine (gapCount_good_whp H hτ hτ2 hδ hδ1 (show 0 < ε / 3 by linarith)).mono_eventually ?_
  filter_upwards [eventually_ge_atTop 1,
    eventually_le_rpow (gapCountC τ₀ τ δ (ε / 3)) (show 0 < ε / 3 by linarith)]
    with n hn hnC ω hω E hE
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have key := gapCount_step (hr n) H.tau_pos H.tau_lt.le hn hτ hτ2 hτC hδ hδ1
    (show 0 < ε / 3 by linarith) hω hE
  have hbound : |lssDiff (B n) (A n) (Z n ω) (gapAbove E)| ≤ (n : ℝ) ^ ε := by
    refine key.trans ((mul_le_mul_of_nonneg_right hnC (by positivity)).trans (le_of_eq ?_))
    rw [← Real.rpow_add hn0]
    congr 1
    ring
  simpa only [lssDiff, sum_above, integral_above] using hbound

end AnisotropicLocalLaws
