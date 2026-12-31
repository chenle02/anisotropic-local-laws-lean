import Mathlib

/-! # The normalized real trace transform

`pbTrace` sums the real scalar resolvents with an explicit normalization N.
The sum contains one term per spectral value, so the normalization need not
be the number of terms.
-/

open Filter Set Topology

namespace AnisotropicLocalLaws.TraceFunctional

variable {ι : Type*} [Fintype ι] [Nonempty ι] (N : ℝ) (v : ι → ℝ)

/-- The real trace transform `P_B(h) = N⁻¹ ∑ (v_i - h)⁻¹`. -/
noncomputable def pbTrace (h : ℝ) : ℝ := N⁻¹ * ∑ i, (v i - h)⁻¹

end AnisotropicLocalLaws.TraceFunctional
