import AnisotropicLocalLaws.Eigenvalues.OutsideImaginaryPart
import AnisotropicLocalLaws.LinearStatistics.Steps
import AnisotropicLocalLaws.Probability.NetLipschitz

/-! # Eventual enlargement of high probability events

`WHP.mono_eventually` preserves high probability when the events are enlarged
at all sufficiently large sizes.
The measures are assumed finite at each size.
-/

open MeasureTheory Filter Set Metric
open scoped Matrix BigOperators

namespace AnisotropicLocalLaws

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ} {A : ∀ n, Matrix (Fin n) (Fin n) ℝ}
  {atoms : ℕ → Finset ℝ} {ι : ℕ → Type*} {l u : ∀ n, ι n → ℝ} {τ₀ τ τA δ K : ℝ} {c : ℝ → ℝ}

theorem WHP.mono_eventually {Ξ₁ Ξ₂ : ∀ n, Set (Ω n)} [∀ n, IsFiniteMeasure (μ n)] (h : WHP μ Ξ₁)
    (hs : ∀ᶠ n in atTop, Ξ₁ n ⊆ Ξ₂ n) : WHP μ Ξ₂ := by
  intro D hD
  filter_upwards [h D hD, hs] with n h1 h2
  exact (measureReal_mono (compl_subset_compl.mpr h2)).trans h1

variable [∀ n, IsProbabilityMeasure (μ n)]

end AnisotropicLocalLaws
