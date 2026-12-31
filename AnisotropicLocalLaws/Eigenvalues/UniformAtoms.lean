import AnisotropicLocalLaws.LocalLaw.EventualRegularity
import AnisotropicLocalLaws.LocalLaw.UniformCore

/-! # Atom rigidity uniformly over models

`rigidity_i_uniform` gives a positive isolation radius and a common high probability
threshold for all models with fixed standing parameters and regular endpoints.
`atom_isolation_uniform` writes the simultaneous atom isolation and eigenspace
dimension formulas explicitly.
-/

open MeasureTheory Filter Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

/-- Fixed standing parameters and regular endpoints give a positive radius `rigCA τ₀ τ`
and simultaneous atom isolation and multiplicity formulas with a common size threshold. -/
theorem rigidity_i_uniform {τ₀ C4 cχ τ : ℝ} {r : ℝ → ℝ → ℕ} (h0 : 0 < τ₀) (h01 : τ₀ ≤ 1)
    (hc : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    0 < rigCA τ₀ τ ∧
    UWHP.{u} (fun _ M => ModelAt M τ₀ C4 cχ r ∧
        ∀ e : Bool × Fin (detN M.B M.A), ∃ he,
          IsRegularEdge M.B M.A τ (endPt (detL M.B M.A) (detR M.B M.A) e) he)
      (fun _ M => rigEvent (rigCA τ₀ τ) M (detAtoms M.B M.A)) := by
  refine ⟨rigCA_pos h0 hτ, fun D hD => ?_⟩
  by_cases hC : 1 ≤ C4 ∧ cχ ≤ 1 / 2
  · filter_upwards [rigidity_atoms_uniform.{u, 0} (r := r) h0 h01 hC.1 hc hC.2 hτ hτ1
      (greenCompressed_of_lemma comparisonLemma h0 h01 (edgeTau_pos h0 hτ)
        ((edgeTau_le h0 hτ hτ1).trans hτ1)) hD, eventually_ge_atTop 1] with n hn hn1 M HM
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
    have hp' : (0 : ℝ) < M.p := (mul_pos h0 hn').trans_le HM.1.aspect_low
    have hp1 : 0 < M.p := by exact_mod_cast hp'
    have : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
    have : Nonempty (Fin M.p) := ⟨⟨0, hp1⟩⟩
    exact hn M HM.1 (detAtoms M.B M.A) (Fin (detN M.B M.A)) (detL M.B M.A) (detR M.B M.A)
      (suppInput_detLaw HM.1.symm_B HM.1.symm_A) HM.2
  · filter_upwards [eventually_ge_atTop 2] with n hn M HM
    exact absurd ⟨HM.1.one_le_C4_of_size h0 (by omega), HM.1.c_le_of_size hn⟩ hC

/-- For every positive D, all sufficiently large models with the fixed standing parameters
and regular endpoints satisfy simultaneous atom isolation and multiplicity formulas
with failure probability at most n^{-D}. -/
theorem atom_isolation_uniform {τ₀ C4 cχ τ : ℝ} {r : ℝ → ℝ → ℕ} (h0 : 0 < τ₀) (h01 : τ₀ ≤ 1)
    (hc : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ ≤ 1) {D : ℝ} (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, ModelAt M τ₀ C4 cχ r →
      (∀ e : Bool × Fin (detN M.B M.A), ∃ he,
        IsRegularEdge M.B M.A τ (endPt (detL M.B M.A) (detR M.B M.A) e) he) →
      M.μ.real {ω | ∀ γ ∈ detAtoms M.B M.A,
        spectrum ℝ ((M.Z ω)ᵀ * M.A * M.Z ω + M.B) ∩
          Ioo (γ - rigCA τ₀ τ) (γ + rigCA τ₀ τ) = {γ} ∧
        (kerDim ((M.Z ω)ᵀ * M.A * M.Z ω + M.B) γ : ℝ) = kerDim M.B γ - M.A.rank ∧
        (kerDim ((M.Z ω)ᵀ * M.A * M.Z ω + M.B) γ : ℝ) =
          M.p * (detLaw M.B M.A).real {γ}}ᶜ ≤ (n : ℝ) ^ (-D) := by
  filter_upwards [(rigidity_i_uniform (C4 := C4) (r := r) h0 h01 hc hτ hτ1).2 D hD]
    with n hn M HM hR
  exact hn M ⟨HM, hR⟩

end AnisotropicLocalLaws
