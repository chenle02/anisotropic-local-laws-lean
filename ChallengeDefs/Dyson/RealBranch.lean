import Mathlib
import ChallengeDefs.Dyson.AdmissibleParameter
import ChallengeDefs.Eigenvalues.AtomGap

/-! Definitions copied from `AnisotropicLocalLaws.Dyson.RealBranch` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Set Topology

open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]

/-- `φ(u) = n⁻¹ Tr (A (I + uA)⁻¹)` for real `u`. -/
noncomputable def phiReal (A : Matrix n n ℝ) (u : ℝ) : ℝ :=
  (Fintype.card n : ℝ)⁻¹ * Matrix.trace (A * (1 + u • A)⁻¹)

/-- `x(h) = h + n⁻¹ Tr (A (I + m̃(h) A)⁻¹)`. -/
noncomputable def xReal (B : Matrix p p ℝ) (A : Matrix n n ℝ) (h : ℝ) : ℝ := h + phiReal A (mtilde n B h)

/-- `𝒟₊ = {h ∈ 𝒟 : x'(h) > 0}`. -/
def DomPlus (B : Matrix p p ℝ) (A : Matrix n n ℝ) : Set ℝ :=
  {h | h ∈ admD B A ∧ 0 < deriv (xReal B A) h}

/-- F is a probability measure representing m as `(p/n)` times its Stieltjes transform
on the upper half-plane, in the Marchenko–Pastur and Silverstein–Bai formulation. -/
def IsLimitLaw (B : Matrix p p ℝ) (A : Matrix n n ℝ) (F : Measure ℝ) : Prop :=
  IsProbabilityMeasure F ∧ ∀ z : ℂ, 0 < z.im → mdet B A z =
    (((Fintype.card p : ℝ) / Fintype.card n : ℝ) : ℂ) * ∫ t, ((t : ℂ) - z)⁻¹ ∂F

end AnisotropicLocalLaws
