import AnisotropicLocalLaws.LinearStatistics.GapSequence
import AnisotropicLocalLaws.LocalLaw.UniformCore

/-! # Eigenvalue counts uniform over models and cuts

`gap_count_uniform_without_regularity` bounds the difference between the number
of eigenvalues above a cut and the corresponding deterministic mass times the dimension.
One high probability event controls all cuts at a fixed distance from the support,
with a size threshold uniform over models with fixed standing constants.
-/

open MeasureTheory Filter Set Metric
open scoped Matrix Matrix.Norms.L2Operator Topology

universe u

namespace AnisotropicLocalLaws

/-- Under fixed standing constants, one size threshold bounds the failure probability
for simultaneous eigenvalue counts above every real cut separated from the support.
The count error is at most nᵋ and the failure probability at most n⁻ᴰ. -/
theorem gap_count_uniform_without_regularity {τ₀ C4 cχ δ : ℝ}
    {r : ℝ → ℝ → ℕ} (h0 : 0 < τ₀) (hc : 0 < cχ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, ModelAt M τ₀ C4 cχ r →
      M.μ.real {ω | ∀ E : ℝ,
        δ ≤ Metric.infDist E (detLaw M.B M.A).support →
        |((Finset.univ.filter fun j => E < lssEig
            (M.B + (M.Z ω)ᵀ * M.A * M.Z ω) j).card : ℝ) -
          M.p * (detLaw M.B M.A).real (Set.Ioi E)| ≤ (n : ℝ) ^ ε}ᶜ ≤
        (n : ℝ) ^ (-D) := by
  have ht : 0 < min τ₀ (1 / 2 : ℝ) := lt_min h0 (by norm_num)
  have ht1 : min τ₀ (1 / 2 : ℝ) < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have key := model_select_data (τ₀ := min τ₀ (1 / 2)) (C4 := C4) (cχ := cχ)
    (r := r) ht ht1.le hc (X := Unit) () (G := fun _ _ _ => True)
    (P := fun n M _ => M.μ.real {ω | ∀ E : ℝ,
      δ ≤ Metric.infDist E (detLaw M.B M.A).support →
      |((Finset.univ.filter fun j => E < lssEig
          (M.B + (M.Z ω)ᵀ * M.A * M.Z ω) j).card : ℝ) -
        M.p * (detLaw M.B M.A).real (Set.Ioi E)| ≤ (n : ℝ) ^ ε}ᶜ ≤
          (n : ℝ) ^ (-D)) (fun _ => trivial) (fun s _ Hs _ => by
      have hC4 : 0 < C4 := lt_of_lt_of_le one_pos
        ((Hs 1).one_le_C4_of_size ht le_rfl)
      have H := modelSeq_of_modelAt ht ht1 hC4 hc Hs
      exact gap_count_seq_without_regularity H hδ hδ1 hε D hD)
  filter_upwards [key, eventually_ge_atTop 1] with n hn hn1 M HM
  exact hn M () (HM.relax hn1 ht (min_le_left _ _) le_rfl le_rfl) trivial

end AnisotropicLocalLaws
