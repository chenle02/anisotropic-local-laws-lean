import Mathlib
import ChallengeDefs.LinearAlgebra.ResolventCalculus
import ChallengeDefs.Stieltjes.EmpiricalMeasure

/-! Definitions copied from `AnisotropicLocalLaws.Stieltjes.Density` by `scripts/comparator/generate.py`. -/

namespace AnisotropicLocalLaws.Density

open MeasureTheory Filter Topology Set Real

section Inversion

/-- The Stieltjes transform `S_ν(z) = ∫ (t - z)⁻¹ dν(t)` (mathlib's
`resolventTransform` for `𝕜 = ℝ`, `A = ℂ`, written out). -/
noncomputable def stieltjes (ν : Measure ℝ) (z : ℂ) : ℂ := ∫ t, ((t : ℂ) - z)⁻¹ ∂ν

end Inversion

end AnisotropicLocalLaws.Density
