import AnisotropicLocalLaws.Probability.CumulantBounds
import AnisotropicLocalLaws.Probability.CumulantExpansionCore

/-! # Cumulant expansion with derivative bounds

`cumulant_expansion_general` expands the expectation of `ξ f(ξ)` for a centered variable
with a finite moment of order `l + 2`, with separate central and tail derivative bounds.
`cumulant_expansion_integrable` proves integrability of the terms under these bounds.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

namespace AnisotropicLocalLaws

section General
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- For a centered real variable with finite absolute moment of order `l + 2`,
the cumulant expansion through order `l` has a remainder bounded by that moment
and its tail, multiplied by the respective bounds on the derivative of order `l + 1`. -/
theorem cumulant_expansion_general {ξ : Ω → ℝ} (hm : AEStronglyMeasurable ξ μ) (l : ℕ)
    (hint : Integrable (fun ω => |ξ ω| ^ (l + 2)) μ) (hmean : ∫ ω, ξ ω ∂μ = 0) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ((l + 1 : ℕ) : WithTop ℕ∞) f) {s M1 M2 : ℝ} (hs : 0 ≤ s)
    (hM1 : ∀ t, |t| ≤ s → ‖iteratedDeriv (l + 1) f t‖ ≤ M1)
    (hM2 : ∀ᵐ ω ∂μ, s < |ξ ω| → ∀ t, |t| ≤ |ξ ω| → ‖iteratedDeriv (l + 1) f t‖ ≤ M2) :
    ‖(∫ ω, (ξ ω : ℂ) * f (ξ ω) ∂μ) - ∑ k ∈ Finset.Icc 1 l,
        kappa (k + 1) ξ μ / (k.factorial : ℂ) * ∫ ω, iteratedDeriv k f (ξ ω) ∂μ‖ ≤
      PowerCounting.hkrConst l * ((∫ ω, |ξ ω| ^ (l + 2) ∂μ) * M1 +
        (∫ ω, {ω | s < |ξ ω|}.indicator (fun ω => |ξ ω| ^ (l + 2)) ω ∂μ) * M2) :=
  expansion_centered hm l hint hmean
    (kappa_rec hm (integrable_abs_pow_of_le hm (Nat.le_succ (l + 1)) hint)) hf hs hM1 hM2

/-- Under the moment and derivative bounds, `ξ f(ξ)`, the derivatives
`f⁽ᵏ⁾(ξ)` for `k ≤ l`, and the tail moment are integrable. -/
theorem cumulant_expansion_integrable {ξ : Ω → ℝ} (hm : AEStronglyMeasurable ξ μ) (l : ℕ)
    (hint : Integrable (fun ω => |ξ ω| ^ (l + 2)) μ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ((l + 1 : ℕ) : WithTop ℕ∞) f) {s M1 M2 : ℝ} (hs : 0 ≤ s)
    (hM1 : ∀ t, |t| ≤ s → ‖iteratedDeriv (l + 1) f t‖ ≤ M1)
    (hM2 : ∀ᵐ ω ∂μ, s < |ξ ω| → ∀ t, |t| ≤ |ξ ω| → ‖iteratedDeriv (l + 1) f t‖ ≤ M2) :
    Integrable (fun ω => (ξ ω : ℂ) * f (ξ ω)) μ ∧
      (∀ k, k ≤ l → Integrable (fun ω => iteratedDeriv k f (ξ ω)) μ) ∧
      Integrable (fun ω => {ω | s < |ξ ω|}.indicator (fun ω => |ξ ω| ^ (l + 2)) ω) μ := by
  have hM1n : 0 ≤ M1 := (norm_nonneg _).trans (hM1 0 (by rwa [abs_zero]))
  refine ⟨integrable_mul_comp hm hint hf hM1n hM1 hM2,
    fun k hk => integrable_iteratedDeriv_comp hm hint hf hk hM1n hM1 hM2, ?_⟩
  exact (integrable_tailPow hm s hint).congr
    (Filter.Eventually.of_forall fun ω => (indicator_abs_pow ξ s (l + 2) ω).symm)

end General

end AnisotropicLocalLaws
