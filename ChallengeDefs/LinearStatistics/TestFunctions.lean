import Mathlib

/-! Definitions copied from `AnisotropicLocalLaws.LinearStatistics.TestFunctions` by `scripts/comparator/generate.py`. -/

open MeasureTheory Set Metric Filter Topology

open scoped Convolution

namespace AnisotropicLocalLaws

/-- A function is C² on the open δ-neighborhood of S, with its value and first two
derivatives bounded there by K. Its values outside the neighborhood are unrestricted. -/
structure LssClass (S : Set ℝ) (δ K : ℝ) (f : ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ 2 f (thickening δ S)
  bound0 : ∀ x ∈ thickening δ S, |f x| ≤ K
  bound1 : ∀ x ∈ thickening δ S, |deriv f x| ≤ K
  bound2 : ∀ x ∈ thickening δ S, |deriv (deriv f) x| ≤ K

end AnisotropicLocalLaws
