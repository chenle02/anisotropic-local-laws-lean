import Mathlib
import ChallengeDefs.BoundedSupport.Subdomains
import ChallengeDefs.Dyson.AdmissibleParameter

/-! Definitions copied from `AnisotropicLocalLaws.Ridge.Linearization` by `scripts/comparator/generate.py`. -/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder BigOperators

namespace AnisotropicLocalLaws

section Quad

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `λ_min(M)`: the least point of the spectrum of a real matrix. -/
noncomputable def lamMin (M : Matrix ι ι ℝ) : ℝ := sInf (spectrum ℝ M)

end Quad

section Ridge

variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {Sg Sh V : Matrix p p ℝ} {A : Matrix n n ℝ}

/-- Sh is a symmetric invertible square root of Sg. -/
structure IsRoot (Sg Sh : Matrix p p ℝ) : Prop where
  symm : Shᵀ = Sh
  sq : Sh * Sh = Sg
  unit : IsUnit Sh

/-- `B_V = Σ^{-1/2} V Σ^{-1/2}`. -/
noncomputable def ridgeB (Sh V : Matrix p p ℝ) : Matrix p p ℝ := Sh⁻¹ * V * Sh⁻¹

/-- `Q_V = (Σ^{1/2} Zᵀ A Z Σ^{1/2} + V)⁻¹`. -/
noncomputable def ridgeQ (Sh V : Matrix p p ℝ) (A : Matrix n n ℝ) (Z : Matrix n p ℝ) :
    Matrix p p ℝ := (Sh * Zᵀ * A * Z * Sh + V)⁻¹

/-- The deterministic inverse `(V + qΣ)⁻¹`. -/
noncomputable def ridgeQbar (Sg V : Matrix p p ℝ) (q : ℝ) : Matrix p p ℝ := (V + q • Sg)⁻¹

end Ridge

end AnisotropicLocalLaws
