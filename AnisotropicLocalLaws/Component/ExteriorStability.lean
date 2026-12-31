import AnisotropicLocalLaws.Component.ExteriorBounds
import AnisotropicLocalLaws.Stability.GridStability

/-! # Deterministic stability bounds outside the support

`inv_le_Kext` bounds the inverse norm parameter and one by the exterior constant.
`ext_detBounds` packages deterministic bounds on the exterior domain with constant
`Kext τ τ₀ τ' + 2τ⁻¹`.
-/

open MeasureTheory Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section Det
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  [Nonempty p] [Nonempty n] {B : Matrix p p ℝ} {A : Matrix n n ℝ} {F : Measure ℝ}

/-- `τ₀⁻¹ ≤ Kext` and `1 ≤ Kext`. -/
theorem inv_le_Kext {τ τ₀ τ' : ℝ} (hτ : 0 < τ) (h0 : 0 < τ₀) (h01 : τ₀ ≤ 1) (h' : 0 < τ')
    (h1' : τ' ≤ 1) : τ₀⁻¹ ≤ Kext τ τ₀ τ' ∧ 1 ≤ Kext τ τ₀ τ' := by
  have hν := inv_pos.mpr (nuExt_pos hτ h0 h')
  have h1 := two_le_inv_nuExt hτ h0 h'
  have h2 : 2 ≤ 2 / τ' := by rw [le_div_iff₀ h']; linarith
  have h4 : 1 ≤ τ₀⁻¹ := (one_le_inv₀ h0).mpr h01
  have h3 : τ₀⁻¹ ≤ Kext τ τ₀ τ' := by
    have := le_Kext hτ h0 h01 h' h1'
    nlinarith
  exact ⟨h3, h4.trans h3⟩

/-- On `Θ̃^out(τ, τ')` the bundle `DetBounds` holds with `K = Kext + 2τ⁻¹`. -/
theorem ext_detBounds (hB : Bᵀ = B) (hA : Aᵀ = A) (hF : IsLimitLaw B A F) {τ τ₀ τ' : ℝ}
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (h0 : 0 < τ₀) (h01 : τ₀ ≤ 1) (h' : 0 < τ') (h1' : τ' ≤ 1)
    (hnA : ‖cx A‖ ≤ τ₀⁻¹) (hnB : ‖cx B‖ ≤ τ₀⁻¹)
    (hy1 : τ₀ ≤ (Fintype.card p : ℝ) / Fintype.card n)
    (hy2 : (Fintype.card p : ℝ) / Fintype.card n ≤ τ₀⁻¹)
    {z : ℂ} (hz : z ∈ ThetaOut F τ τ') :
    DetBounds B A z (mdet B A z) (Kext τ τ₀ τ' + 2 * τ⁻¹) := by
  obtain ⟨k1, k2⟩ := inv_le_Kext hτ h0 h01 h' h1'
  have hMR := ext_norm_bounds hB hA hF hτ hτ1 h0 h01 h' h1' hnA hnB hy1 hy2 hz
  have hn : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hτi : 0 ≤ 2 * τ⁻¹ := by positivity
  have g1 := norm_nonneg (Mof B z (phi A (mdet B A z)))
  have g2 := norm_nonneg (Rof A (mdet B A z))
  have hz2 := norm_le_of_mem_ThetaOut hz
  refine ⟨by linarith, hB, hA, hz.2.2.1, mdet_spec hB hA hz.2.2.1, ?_, ?_, by linarith,
    by linarith, by linarith, by linarith, by linarith⟩
  · rw [← div_le_iff₀ hn]; linarith
  · have h1 : (Fintype.card n : ℝ) ≤ τ₀⁻¹ * Fintype.card p := by
      rw [le_div_iff₀ hn] at hy1
      rwa [← div_eq_inv_mul, le_div_iff₀ h0, mul_comm]
    exact h1.trans (by gcongr; linarith)

end Det

end AnisotropicLocalLaws
