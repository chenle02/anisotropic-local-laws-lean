import AnisotropicLocalLaws.Stability.Step

/-! # One-step and segment stability outside the support

`stab_gStep_out` gives one-step stability on an exterior domain.
`stab_iterate_out` gives segment stability under the same explicit size conditions.
`stab_step_out` gives constants and a threshold uniform in the deterministic matrices.
-/

open MeasureTheory Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section Det
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  [Nonempty p] [Nonempty n] {B : Matrix p p ℝ} {A : Matrix n n ℝ} {F : Measure ℝ}
  {τ τ₀ τ' : ℝ}

/-- Separation from the limiting support and the explicit size conditions give
one-step stability with g = 1 on an exterior vertical domain. -/
theorem stab_gStep_out (hB : Bᵀ = B) (hA : Aᵀ = A) (hF : IsLimitLaw B A F) (hτ : 0 < τ)
    (hτ1 : τ ≤ 1) (h0 : 0 < τ₀) (h01 : τ₀ ≤ 1) (h' : 0 < τ') (h1' : τ' ≤ 1)
    (hnA : ‖cx A‖ ≤ τ₀⁻¹) (hnB : ‖cx B‖ ≤ τ₀⁻¹)
    (hy1 : τ₀ ≤ (Fintype.card p : ℝ) / Fintype.card n)
    (hy2 : (Fintype.card p : ℝ) / Fintype.card n ≤ τ₀⁻¹)
    {S : ℕ → Set ℂ} {N : ℕ} (hN : 1 ≤ N) (hNtop : 1 + mesh N ≤ τ⁻¹) (D : SegDomAt τ S N)
    (hsub : ∀ w ∈ S N, τ' ≤ Metric.infDist w.re F.support)
    (hlog : (Real.log N)⁻¹ ≤
      stabStepEps τ₀ (2 * τ⁻¹) (Kext τ τ₀ τ')⁻¹ (outCD τ τ₀ τ'))
    (hN3 : 2 * τ₀⁻¹ * (N : ℝ) ^ (-3 : ℝ) ≤
      descLam τ₀ (Kext τ τ₀ τ')⁻¹ (outCD τ τ₀ τ') / 2) :
    GStepAt B A S N (fun _ => 1) (outC0 τ τ₀ τ') := by
  have hK := inv_le_Kext hτ h0 h01 h' h1'
  have hKpos : 0 < Kext τ τ₀ τ' := lt_of_lt_of_le one_pos hK.2
  have hmemO : ∀ w ∈ S N, w ∈ ThetaOut F τ τ' := fun w hw =>
    ⟨D.re_le w hw, hsub w hw, D.im_pos hN hw, D.high w hw⟩
  refine stab_gStep_of_D hB hA h0 h01 hnA hnB hy1 hy2 hτ hN hNtop D (inv_pos.mpr hKpos)
    (inv_le_one_of_one_le₀ hK.2) (outCD_pos hτ h0 h') ?_ ?_ hlog hN3
  · intro w hw
    rw [inv_inv]
    exact ext_norm_bounds hB hA hF hτ hτ1 h0 h01 h' h1' hnA hnB hy1 hy2 (hmemO w hw)
  · intro w hw
    have hw0 := D.im_pos hN hw
    have hs := mdet_spec hB hA hw0
    exact D_lower_of_imh hB hA hw0 hs.1 hs.2 (isUnit_one_add_smul hA hs.1)
      (isUnit_Mof_of_im hB hA hw0 hs.1)
      (ext_im_bounds hB hA hF hτ h0 h01 h' hnA hnB hy1 hy2 (hmemO w hw)).1.2

/-- Separation from the limiting support and the explicit size conditions give
segment stability with g = 1 on an exterior vertical domain. -/
theorem stab_iterate_out (hB : Bᵀ = B) (hA : Aᵀ = A) (hF : IsLimitLaw B A F) (hτ : 0 < τ)
    (hτ1 : τ ≤ 1) (h0 : 0 < τ₀) (h01 : τ₀ ≤ 1) (h' : 0 < τ') (h1' : τ' ≤ 1)
    (hnA : ‖cx A‖ ≤ τ₀⁻¹) (hnB : ‖cx B‖ ≤ τ₀⁻¹)
    (hy1 : τ₀ ≤ (Fintype.card p : ℝ) / Fintype.card n)
    (hy2 : (Fintype.card p : ℝ) / Fintype.card n ≤ τ₀⁻¹)
    {S : ℕ → Set ℂ} {N : ℕ} (hN : 1 ≤ N) (hNtop : 1 + mesh N ≤ τ⁻¹) (D : SegDomAt τ S N)
    (hsub : ∀ w ∈ S N, τ' ≤ Metric.infDist w.re F.support)
    (hlog : (Real.log N)⁻¹ ≤
      stabStepEps τ₀ (2 * τ⁻¹) (Kext τ τ₀ τ')⁻¹ (outCD τ τ₀ τ'))
    (hN3 : 2 * τ₀⁻¹ * (N : ℝ) ^ (-3 : ℝ) ≤
      descLam τ₀ (Kext τ τ₀ τ')⁻¹ (outCD τ τ₀ τ') / 2) :
    GStableAt B A τ S N (fun _ => 1) (outC0 τ τ₀ τ') := by
  exact gStableAt_of_step hN hτ hNtop D
    (stab_gStep_out hB hA hF hτ hτ1 h0 h01 h' h1' hnA hnB hy1 hy2 hN hNtop D hsub hlog hN3)

end Det

/-- Fixed separation, matrix norm and aspect ratio parameters give a common
constant and size threshold for one-step stability on exterior vertical domains. -/
theorem stab_step_out {τ τ₀ τ' : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) (h0 : 0 < τ₀) (h01 : τ₀ ≤ 1)
    (h' : 0 < τ') (h1' : τ' < 1) :
    ∃ C0 : ℝ, 1 ≤ C0 ∧ ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
      ∀ (p : ℕ) (B : Matrix (Fin p) (Fin p) ℝ) (A : Matrix (Fin n) (Fin n) ℝ),
        Bᵀ = B → Aᵀ = A → ‖cx A‖ ≤ τ₀⁻¹ → ‖cx B‖ ≤ τ₀⁻¹ → τ₀ * n ≤ p → (p : ℝ) ≤ τ₀⁻¹ * n →
        ∀ S : ℕ → Set ℂ, SegDomAt τ S n →
          (∀ w ∈ S n, ∀ x ∈ (detLaw B A).support, τ' ≤ |w.re - x|) →
          GStepAt B A S n (fun _ => 1) C0 := by
  have hK := inv_le_Kext hτ h0 h01 h' h1'.le
  have hKpos : 0 < Kext τ τ₀ τ' := lt_of_lt_of_le one_pos hK.2
  have hϑ : 0 < (Kext τ τ₀ τ')⁻¹ := inv_pos.mpr hKpos
  have hϑ1 : (Kext τ τ₀ τ')⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hK.2
  have hcD := outCD_pos hτ h0 h'
  have hτi : 0 ≤ 2 * τ⁻¹ := by positivity
  obtain ⟨n0, hn0⟩ := exists_n0_stab (2 * τ₀⁻¹) hτ hτ1
    (stabStepEps_pos h0 hτi hϑ hϑ1 hcD) (half_pos (descLam_pos h0 hϑ hϑ1 hcD))
  refine ⟨outC0 τ τ₀ τ', le_max_left _ _, n0, ?_⟩
  intro n hn p B A hB hA hnA hnB hp1 hp2 S D hsub
  obtain ⟨hn1, hntop, hlog, hn3⟩ := hn0 n hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hp : 0 < p := Nat.cast_pos.mp (lt_of_lt_of_le (mul_pos h0 hnpos) hp1)
  have : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  have hy1 : τ₀ ≤ (Fintype.card (Fin p) : ℝ) / Fintype.card (Fin n) := by
    rw [Fintype.card_fin, Fintype.card_fin, le_div_iff₀ hnpos]; exact hp1
  have hy2 : (Fintype.card (Fin p) : ℝ) / Fintype.card (Fin n) ≤ τ₀⁻¹ := by
    rw [Fintype.card_fin, Fintype.card_fin, div_le_iff₀ hnpos]; exact hp2
  refine stab_gStep_out hB hA (isLimitLaw_detLaw hB hA) hτ hτ1.le h0 h01 h' h1'.le hnA hnB hy1 hy2
    hn1 hntop D (fun w hw => ?_) hlog hn3
  rw [Metric.le_infDist (Measure.nonempty_support (IsProbabilityMeasure.ne_zero _))]
  intro t ht
  rw [Real.dist_eq]
  exact hsub w hw t ht

end AnisotropicLocalLaws
