import Mathlib
import ChallengeDefs.BoundedSupport.Subdomains

/-! Definitions copied from `AnisotropicLocalLaws.Eigenvalues.AtomGap` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Set Topology

open scoped BigOperators

namespace AnisotropicLocalLaws

section Stieltjes

variable {ν : Measure ℝ} [IsFiniteMeasure ν]

/-- The real Stieltjes transform `∫ (t - x)⁻¹ ν(dt)`. -/
noncomputable def stj (ν : Measure ℝ) (x : ℝ) : ℝ := ∫ t, (t - x)⁻¹ ∂ν

end Stieltjes

section Phi

/-- `φ(u) = n⁻¹ Tr A(I + uA)⁻¹ = n⁻¹ Σ_i a_i/(1 + a_i u)`, for the eigenvalues `a_i` of `A`. -/
noncomputable def phiA {N : ℕ} (a : Fin N → ℝ) (n : ℝ) (u : ℝ) : ℝ :=
  n⁻¹ * ∑ i, a i / (1 + a i * u)

end Phi

section AtomGap

variable {F : Measure ℝ} [IsProbabilityMeasure F] {atoms : Finset ℝ} {ι : Type*}
  {l u : ι → ℝ} {τs : ℝ}

/-- `x` is off the support: not an atom and in no interval component. -/
def OffSupp (atoms : Finset ℝ) {ι : Type*} (l u : ι → ℝ) (x : ℝ) : Prop :=
  x ∉ atoms ∧ ∀ k, x ∉ Set.Icc (l k) (u k)

end AtomGap

end AnisotropicLocalLaws
