import Mathlib
import ChallengeDefs.Eigenvalues.AtomGap

/-! Definitions copied from `AnisotropicLocalLaws.Dyson.LimitingMeasure` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Set Topology

open scoped Matrix Matrix.Norms.L2Operator BigOperators

open AnisotropicLocalLaws.StieltjesTransform (stieltjes)

open AnisotropicLocalLaws.EmpiricalMeasure (empiricalMeasure)

namespace AnisotropicLocalLaws

variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]

/-- `F` is a probability measure, compactly supported, and `m(z) = (p/n) ∫ (t - z)⁻¹ F(dt)` on the
upper half plane. -/
def IsDetLaw (B : Matrix p p ℝ) (A : Matrix n n ℝ) (F : Measure ℝ) : Prop :=
  IsProbabilityMeasure F ∧ (∃ R : ℝ, F (Icc (-R) R)ᶜ = 0) ∧ ∀ z : ℂ, 0 < z.im →
    mdet B A z = (((Fintype.card p : ℝ) / Fintype.card n : ℝ) : ℂ) * ∫ t : ℝ, ((t : ℂ) - z)⁻¹ ∂F

open Classical in
/-- A probability measure whose Stieltjes transform is `(n/p)m`, if one exists;
otherwise the Dirac measure at zero. -/
noncomputable def detLaw (B : Matrix p p ℝ) (A : Matrix n n ℝ) : Measure ℝ :=
  if h : ∃ F, IsDetLaw B A F then h.choose else Measure.dirac 0

section Emp

variable {B : Matrix p p ℝ} {A : Matrix n n ℝ} {z z' : ℂ}

omit [Fintype p] [DecidableEq p] [DecidableEq n] in
/-- `H = B + ZᵀAZ` is symmetric. -/
theorem physH_hermitian (hB : Bᵀ = B) (hA : Aᵀ = A) (Z : Matrix n p ℝ) :
    (cx (B + Zᵀ * A * Z)).IsHermitian :=
  real_symmetric_matrix_hermitian _ (by
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hA, hB, Matrix.mul_assoc])

variable [Nonempty p]

end Emp

end AnisotropicLocalLaws
