import AnisotropicLocalLaws.LocalLaw.ModelClass

/-! # Spectral confinement uniformly over regular models

`rigidity_ii_guarded` gives uniform high probability confinement for restricted parameters.
`eigenvalues_near_support_uniform` gives a common size threshold for all models with fixed standing
parameters and regular endpoints, confining all eigenvalues within n^{-2/3+ε}
of the deterministic support.
-/

open MeasureTheory Filter Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

/-- For `τ₀ ≤ 1/2`, `C4 ≥ 1`, `cχ ≤ 1/2` and `τ ≤ 1/2`, a common threshold gives
spectral confinement within n^{-2/3+ε} of the support over all admissible regular models. -/
theorem rigidity_ii_guarded {τ₀ C4 cχ τ : ℝ} {r : ℝ → ℝ → ℕ} (h0 : 0 < τ₀) (h02 : τ₀ ≤ 1 / 2)
    (hC4 : 1 ≤ C4) (hc : 0 < cχ) (hc2 : cχ ≤ 1 / 2) (hτ : 0 < τ) (hτ2 : τ ≤ 1 / 2) {ε : ℝ}
    (hε : 0 < ε) :
    UWHP.{u} (fun n M => ModelAt M τ₀ C4 cχ r ∧
        (1 ≤ n → ∀ e : Bool × Fin (detN M.B M.A), ∃ he,
          IsRegularEdge M.B M.A τ (endPt (detL M.B M.A) (detR M.B M.A) e) he))
      (fun n M => {ω | ∀ x ∈ spectrum ℝ ((M.Z ω)ᵀ * M.A * M.Z ω + M.B),
        Metric.infDist x (detLaw M.B M.A).support < (n : ℝ) ^ (-(2 / 3 : ℝ) + ε)}) :=
  (uwhp_iff fun n => ⟨colModel n (2 * n), colModel_two_modelAt h0 h02 hC4 hc hc2 r n,
    fun hn => colModel_two_edges hn hτ2⟩).mpr fun s hs =>
      eventual_rigidity_ii
        (modelSeq_of_modelAt h0 (by linarith) (by linarith) hc fun n => (hs n).1) hτ le_rfl
        (fun n hn => (hs n).2 hn) ε hε

/-- For fixed standing and regularity parameters and positive ε and D, one size threshold
gives failure probability at most n^{-D} for confinement of every eigenvalue
within n^{-2/3+ε} of the deterministic support. -/
theorem eigenvalues_near_support_uniform {τ₀ C4 cχ τ : ℝ} {r : ℝ → ℝ → ℕ} (h0 : 0 < τ₀) (hc : 0 < cχ)
    (hτ : 0 < τ) {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, ModelAt M τ₀ C4 cχ r →
      (∀ e : Bool × Fin (detN M.B M.A), ∃ he,
        IsRegularEdge M.B M.A τ (endPt (detL M.B M.A) (detR M.B M.A) e) he) →
      M.μ.real {ω | ∀ x ∈ spectrum ℝ ((M.Z ω)ᵀ * M.A * M.Z ω + M.B),
        Metric.infDist x (detLaw M.B M.A).support < (n : ℝ) ^ (-(2 / 3 : ℝ) + ε)}ᶜ ≤
          (n : ℝ) ^ (-D) := by
  have key := rigidity_ii_guarded.{u} (τ₀ := min τ₀ (1 / 2)) (C4 := max C4 1)
    (cχ := min cχ (1 / 2)) (τ := min τ (1 / 2)) (r := r) (lt_min h0 (by norm_num))
    (min_le_right _ _) (le_max_right _ _) (lt_min hc (by norm_num)) (min_le_right _ _)
    (lt_min hτ (by norm_num)) (min_le_right _ _) hε D hD
  filter_upwards [key, eventually_ge_atTop 1] with n hn hn1 M HM hR
  exact hn M ⟨HM.relax hn1 (lt_min h0 (by norm_num)) (min_le_left _ _) (le_max_left _ _)
    (min_le_left _ _), fun _ e => (hR e).imp fun _ h => h.mono_tau (min_le_left _ _)⟩

end AnisotropicLocalLaws
