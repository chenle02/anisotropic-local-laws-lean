import AnisotropicLocalLaws.Stability.Step

/-! # One-step and segment stability in the bulk

`stab_gStep_bulk` proves one-step stability with g = 1 in a regular bulk interval.
`stab_iterate_bulk` gives segment stability under the same explicit size conditions.
`stab_step_bulk` gives constants and a threshold uniform in the deterministic matrices.
-/

open MeasureTheory Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section Det
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  [Nonempty p] [Nonempty n] {B : Matrix p p ℝ} {A : Matrix n n ℝ} {τ τ₀ τ' l r : ℝ} {c : ℝ → ℝ}

/-- Bulk regularity and the explicit size conditions give one-step stability
with g = 1 on vertical domains in the trimmed bulk interval. -/
theorem stab_gStep_bulk (hB : Bᵀ = B) (hA : Aᵀ = A) (hτ : 0 < τ) (hτ' : 0 < τ') (hτ'1 : τ' < 1)
    (h0 : 0 < τ₀) (h01 : τ₀ ≤ 1) (hnA : ‖cx A‖ ≤ τ₀⁻¹) (hnB : ‖cx B‖ ≤ τ₀⁻¹)
    (hy1 : τ₀ ≤ (Fintype.card p : ℝ) / Fintype.card n)
    (hy2 : (Fintype.card p : ℝ) / Fintype.card n ≤ τ₀⁻¹) (hreg : RegBulk B A l r τ c)
    {S : ℕ → Set ℂ} {N : ℕ} (hN : 1 ≤ N) (hNtop : 1 + mesh N ≤ τ⁻¹) (D : SegDomAt τ S N)
    (hsub : ∀ w ∈ S N, l + τ' ≤ w.re ∧ w.re ≤ r - τ')
    (hlog : (Real.log N)⁻¹ ≤ stabStepEps τ₀ (2 * τ⁻¹) (imhUp (omegaB c τ') τ τ₀)⁻¹
      (cDbulk (omegaB c τ') τ τ₀))
    (hN3 : 2 * τ₀⁻¹ * (N : ℝ) ^ (-3 : ℝ) ≤
      descLam τ₀ (imhUp (omegaB c τ') τ τ₀)⁻¹ (cDbulk (omegaB c τ') τ τ₀) / 2) :
    GStepAt B A S N (fun _ => 1) (bulkC0 (omegaB c τ') τ τ₀) := by
  obtain ⟨hω, hω1⟩ := omegaB_mem hreg hτ' hτ'1
  have hK := one_le_imhUp hω hω1 hτ h0
  have hKpos : 0 < imhUp (omegaB c τ') τ τ₀ := lt_of_lt_of_le one_pos hK
  have hmemB : ∀ w ∈ S N, w ∈ ThetaBulk l r τ τ' := fun w hw =>
    ⟨D.re_le w hw, hsub w hw, D.im_pos hN hw, D.high w hw⟩
  refine stab_gStep_of_D hB hA h0 h01 hnA hnB hy1 hy2 hτ hN hNtop D (inv_pos.mpr hKpos)
    (inv_le_one_of_one_le₀ hK) (cDbulk_pos hω hτ h0) ?_ ?_ hlog hN3
  · intro w hw
    rw [inv_inv]
    exact (bulk_ext_bounds_i hB hA hτ hτ' hτ'1 h0 h01 hnA hnB hy1 hy2 hreg (hmemB w hw)).1
  · intro w hw
    exact D_lower_bulk hB hA hτ hτ' hτ'1 h0 h01 hnA hnB hy1 hy2 hreg (hmemB w hw)

/-- Bulk regularity and the explicit size conditions give segment stability
with g = 1 on vertical domains in the trimmed bulk interval. -/
theorem stab_iterate_bulk (hB : Bᵀ = B) (hA : Aᵀ = A) (hτ : 0 < τ) (hτ' : 0 < τ') (hτ'1 : τ' < 1)
    (h0 : 0 < τ₀) (h01 : τ₀ ≤ 1) (hnA : ‖cx A‖ ≤ τ₀⁻¹) (hnB : ‖cx B‖ ≤ τ₀⁻¹)
    (hy1 : τ₀ ≤ (Fintype.card p : ℝ) / Fintype.card n)
    (hy2 : (Fintype.card p : ℝ) / Fintype.card n ≤ τ₀⁻¹) (hreg : RegBulk B A l r τ c)
    {S : ℕ → Set ℂ} {N : ℕ} (hN : 1 ≤ N) (hNtop : 1 + mesh N ≤ τ⁻¹) (D : SegDomAt τ S N)
    (hsub : ∀ w ∈ S N, l + τ' ≤ w.re ∧ w.re ≤ r - τ')
    (hlog : (Real.log N)⁻¹ ≤ stabStepEps τ₀ (2 * τ⁻¹) (imhUp (omegaB c τ') τ τ₀)⁻¹
      (cDbulk (omegaB c τ') τ τ₀))
    (hN3 : 2 * τ₀⁻¹ * (N : ℝ) ^ (-3 : ℝ) ≤
      descLam τ₀ (imhUp (omegaB c τ') τ τ₀)⁻¹ (cDbulk (omegaB c τ') τ τ₀) / 2) :
    GStableAt B A τ S N (fun _ => 1) (bulkC0 (omegaB c τ') τ τ₀) := by
  exact gStableAt_of_step hN hτ hNtop D
    (stab_gStep_bulk hB hA hτ hτ' hτ'1 h0 h01 hnA hnB hy1 hy2 hreg hN hNtop D hsub hlog hN3)

end Det

/-- Fixed bulk regularity, matrix norm and aspect ratio parameters give a common
constant and size threshold for one-step stability on trimmed bulk domains. -/
theorem stab_step_bulk {τ τ₀ τ' c₂ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) (h0 : 0 < τ₀) (h01 : τ₀ ≤ 1)
    (h' : 0 < τ') (h1' : τ' < 1) (hc₂ : 0 < c₂) :
    ∃ C0 : ℝ, 1 ≤ C0 ∧ ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
      ∀ (p : ℕ) (B : Matrix (Fin p) (Fin p) ℝ) (A : Matrix (Fin n) (Fin n) ℝ),
        Bᵀ = B → Aᵀ = A → ‖cx A‖ ≤ τ₀⁻¹ → ‖cx B‖ ≤ τ₀⁻¹ → τ₀ * n ≤ p → (p : ℝ) ≤ τ₀⁻¹ * n →
        ∀ (l r : ℝ) (c : ℝ → ℝ), RegBulk B A l r τ c → c (τ' / 2) = c₂ →
        ∀ S : ℕ → Set ℂ, SegDomAt τ S n → (∀ w ∈ S n, l + τ' ≤ w.re ∧ w.re ≤ r - τ') →
          GStepAt B A S n (fun _ => 1) C0 := by
  obtain ⟨ω, hωdef⟩ : ∃ ω : ℝ, ω = 1 / 2 * min c₂ τ' := ⟨_, rfl⟩
  have hω : 0 < ω := by rw [hωdef]; exact mul_pos (by norm_num) (lt_min hc₂ h')
  have hω1 : ω ≤ 1 := by rw [hωdef]; linarith [min_le_right c₂ τ']
  have hK := one_le_imhUp hω hω1 hτ h0
  have hKpos : 0 < imhUp ω τ τ₀ := lt_of_lt_of_le one_pos hK
  have hϑ : 0 < (imhUp ω τ τ₀)⁻¹ := inv_pos.mpr hKpos
  have hϑ1 : (imhUp ω τ τ₀)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hK
  have hcD := cDbulk_pos hω hτ h0
  have hτi : 0 ≤ 2 * τ⁻¹ := by positivity
  obtain ⟨n0, hn0⟩ := exists_n0_stab (2 * τ₀⁻¹) hτ hτ1
    (stabStepEps_pos h0 hτi hϑ hϑ1 hcD) (half_pos (descLam_pos h0 hϑ hϑ1 hcD))
  refine ⟨bulkC0 ω τ τ₀, le_max_left _ _, n0, ?_⟩
  intro n hn p B A hB hA hnA hnB hp1 hp2 l r c hreg hc S D hsub
  obtain ⟨hn1, hntop, hlog, hn3⟩ := hn0 n hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hp : 0 < p := Nat.cast_pos.mp (lt_of_lt_of_le (mul_pos h0 hnpos) hp1)
  have : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  have hy1 : τ₀ ≤ (Fintype.card (Fin p) : ℝ) / Fintype.card (Fin n) := by
    rw [Fintype.card_fin, Fintype.card_fin, le_div_iff₀ hnpos]; exact hp1
  have hy2 : (Fintype.card (Fin p) : ℝ) / Fintype.card (Fin n) ≤ τ₀⁻¹ := by
    rw [Fintype.card_fin, Fintype.card_fin, div_le_iff₀ hnpos]; exact hp2
  have e : omegaB c τ' = ω := by rw [omegaB, hc, hωdef]
  have key := stab_gStep_bulk hB hA hτ h' h1' h0 h01 hnA hnB hy1 hy2 hreg hn1 hntop D hsub
    (by rw [e]; exact hlog) (by rw [e]; exact hn3)
  rw [e] at key
  exact key

end AnisotropicLocalLaws
