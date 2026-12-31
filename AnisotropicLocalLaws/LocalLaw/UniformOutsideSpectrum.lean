import AnisotropicLocalLaws.LocalLaw.ModelClass

/-! # Support-separated local laws uniform over models

`ThetaRigM` is the domain separated from the deterministic support and atoms.
`ThetaRigM.mono` enlarges this domain when its parameter decreases.
`outside_spectrum_guarded` gives the anisotropic law for the stated restricted constants.
`outside_spectrum_uniform` gives a common threshold over all models with fixed
positive constants and regular edges, at scale χ + √(Im m/(nη)).
-/

open MeasureTheory Filter Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

/-- Bounded spectral parameters of positive height separated from the deterministic
support by `n^(-2/3 + τ)` and from its atoms by τA. -/
def ThetaRigM {n : ℕ} (M : RowModel.{u} n) (τ τA : ℝ) : Set ℂ :=
  {z | |z.re| ≤ τ⁻¹ ∧ 0 < z.im ∧ z.im ≤ τ⁻¹ ∧
    (n : ℝ) ^ (-(2 / 3 : ℝ) + τ) ≤ Metric.infDist z.re (detLaw M.B M.A).support ∧
    ∀ γ ∈ detAtoms M.B M.A, τA ≤ |z.re - γ|}

/-- The domain grows when `τ` decreases (`n ≥ 1`). -/
theorem ThetaRigM.mono {n : ℕ} (hn : 1 ≤ n) {M : RowModel.{u} n} {τ τ₁ τA : ℝ} (h1 : 0 < τ₁)
    (h2 : τ₁ ≤ τ) {z : ℂ} (hz : z ∈ ThetaRigM M τ τA) : z ∈ ThetaRigM M τ₁ τA := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := hz
  have hi : τ⁻¹ ≤ τ₁⁻¹ := inv_anti₀ h1 h2
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨a1.trans hi, a2, a3.trans hi,
    (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)).trans a4, a5⟩

/-- For the stated ranges of the standing constants, the support-separated
anisotropic law has one threshold over models with regular edges and all real vectors. -/
theorem outside_spectrum_guarded {τ₀ C4 cχ τ τA : ℝ} {r : ℝ → ℝ → ℕ} (h0 : 0 < τ₀)
    (h02 : τ₀ ≤ 1 / 2) (hC4 : 1 ≤ C4) (hc : 0 < cχ) (hc2 : cχ ≤ 1 / 2) (hτ : 0 < τ)
    (hτ2 : τ ≤ 1 / 2) (hτA : 0 < τA) {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n,
      (ModelAt M τ₀ C4 cχ r ∧ (1 ≤ n → ∀ e : Bool × Fin (detN M.B M.A), ∃ he,
        IsRegularEdge M.B M.A τ (endPt (detL M.B M.A) (detR M.B M.A) e) he)) →
      ∀ z ∈ ThetaRigM M τ τA, ∀ x y : Idx (Fin M.p) (Fin n) → ℝ,
        M.μ.real {ω | (n : ℝ) ^ ε * ((M.χ + √((mdet M.B M.A z).im / (n * z.im))) *
            (√(∑ a, x a ^ 2) * √(∑ a, y a ^ 2))) <
          ‖(fun a => (x a : ℂ)) ⬝ᵥ
            (Jmat M.B M.A z (M.Z ω) - Pimat M.B M.A z (mdet M.B M.A z)).mulVec
              (fun a => (y a : ℂ))‖} ≤ (n : ℝ) ^ (-D) := by
  have fill : ∀ n, ∃ M : RowModel.{u} n, ModelAt M τ₀ C4 cχ r ∧
      (1 ≤ n → ∀ e : Bool × Fin (detN M.B M.A), ∃ he,
        IsRegularEdge M.B M.A τ (endPt (detL M.B M.A) (detR M.B M.A) e) he) := fun n =>
    ⟨colModel n (2 * n), colModel_two_modelAt h0 h02 hC4 hc hc2 r n,
      fun hn => colModel_two_edges hn hτ2⟩
  refine eventually_forall_of_selection fill fun s hs => ?_
  have H := modelSeq_of_modelAt h0 (by linarith) (by linarith) hc fun n => (hs n).1
  have key := eventual_outside_spectrum H hτ hτA le_rfl fun n hn => (hs n).2 hn
  filter_upwards [key ε hε D hD, eventually_ge_atTop 1] with n hn hn1 z hz x y
  exact hn ⟨⟨z, hn1, hz⟩, x, y⟩

/-- With fixed positive standing constants and regular edges, one probability
threshold controls every model, point in the support-separated domain, and pair of real
vectors at scale `χ + √(Im m/(nη))` times their norms. -/
theorem outside_spectrum_uniform {τ₀ C4 cχ τ τA : ℝ} {r : ℝ → ℝ → ℕ} (h0 : 0 < τ₀)
    (hc : 0 < cχ) (hτ : 0 < τ) (hτA : 0 < τA) {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, ModelAt M τ₀ C4 cχ r →
      (∀ e : Bool × Fin (detN M.B M.A), ∃ he,
        IsRegularEdge M.B M.A τ (endPt (detL M.B M.A) (detR M.B M.A) e) he) →
      ∀ z ∈ ThetaRigM M τ τA, ∀ x y : Idx (Fin M.p) (Fin n) → ℝ,
        M.μ.real {ω | (n : ℝ) ^ ε * ((M.χ + √((mdet M.B M.A z).im / (n * z.im))) *
            (√(∑ a, x a ^ 2) * √(∑ a, y a ^ 2))) <
          ‖(fun a => (x a : ℂ)) ⬝ᵥ
            (Jmat M.B M.A z (M.Z ω) - Pimat M.B M.A z (mdet M.B M.A z)).mulVec
              (fun a => (y a : ℂ))‖} ≤ (n : ℝ) ^ (-D) := by
  have key := outside_spectrum_guarded.{u} (τ₀ := min τ₀ (1 / 2)) (C4 := max C4 1)
    (cχ := min cχ (1 / 2)) (τ := min τ (1 / 2)) (τA := τA) (r := r) (lt_min h0 (by norm_num))
    (min_le_right _ _) (le_max_right _ _) (lt_min hc (by norm_num)) (min_le_right _ _)
    (lt_min hτ (by norm_num)) (min_le_right _ _) hτA hε hD
  filter_upwards [key, eventually_ge_atTop 1] with n hn hn1 M HM hR z hz
  exact hn M ⟨HM.relax hn1 (lt_min h0 (by norm_num)) (min_le_left _ _) (le_max_left _ _)
    (min_le_left _ _), fun _ e => (hR e).imp fun _ h => h.mono_tau (min_le_left _ _)⟩ z
    (ThetaRigM.mono hn1 (lt_min hτ (by norm_num)) (min_le_left _ _) hz)

end AnisotropicLocalLaws
