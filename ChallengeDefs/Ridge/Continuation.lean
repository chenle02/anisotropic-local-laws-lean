import Mathlib
import ChallengeDefs.Component.ExteriorBounds
import ChallengeDefs.Dyson.SupportData
import ChallengeDefs.Ridge.Linearization

/-! Definitions copied from `AnisotropicLocalLaws.Ridge.Continuation` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Set Topology

open scoped Matrix Matrix.Norms.L2Operator BigOperators ComplexConjugate

open AnisotropicLocalLaws.StieltjesTransform (stieltjes)

namespace AnisotropicLocalLaws

variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]

/-- `m(z) = (p/n) ∫ (t - z)⁻¹ F(dt)` for every complex `z`, `F = detLaw B A`. -/
noncomputable def mExt (B : Matrix p p ℝ) (A : Matrix n n ℝ) (z : ℂ) : ℂ :=
  (yr p n : ℂ) * stieltjes (detLaw B A) z

/-- `q(z) = n⁻¹ Tr[A (I + m(z) A)⁻¹]`. -/
noncomputable def qExt (B : Matrix p p ℝ) (A : Matrix n n ℝ) (z : ℂ) : ℂ := phi A (mExt B A z)

/-- `M(z) = (B + (q(z) - z) I)⁻¹`. -/
noncomputable def MExt (B : Matrix p p ℝ) (A : Matrix n n ℝ) (z : ℂ) : Matrix p p ℂ :=
  Mof B z (qExt B A z)

section Main

variable [Nonempty p] [Nonempty n] {B : Matrix p p ℝ} {A : Matrix n n ℝ} {z : ℂ}

variable {τ τ₀ : ℝ}

/-- `m₀ = m_V(0)`. -/
noncomputable def ridgeM0 (B : Matrix p p ℝ) (A : Matrix n n ℝ) : ℝ := mReal p n (detLaw B A) 0

/-- `q₀ = q_V(0)`. -/
noncomputable def ridgeQ0 (B : Matrix p p ℝ) (A : Matrix n n ℝ) : ℝ := phiReal A (ridgeM0 B A)

end Main

end AnisotropicLocalLaws
