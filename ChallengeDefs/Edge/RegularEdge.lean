import Mathlib
import ChallengeDefs.BoundedSupport.Iteration
import ChallengeDefs.Dyson.AdmissibleParameter

/-! Definitions copied from `AnisotropicLocalLaws.Edge.RegularEdge` by `scripts/comparator/generate.py`. -/

open scoped Matrix Matrix.Norms.L2Operator BigOperators Topology

namespace AnisotropicLocalLaws

section Defs

variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]

/-- `x(h) = h + n⁻¹ Tr[A (I + m̃(h) A)⁻¹]` for real `h`. -/
noncomputable def xtilde (B : Matrix p p ℝ) (A : Matrix n n ℝ) (h : ℝ) : ℝ :=
  h + (Fintype.card n : ℝ)⁻¹ * Matrix.trace (A * (1 + mtilde n B h • A)⁻¹)

/-- An admissible neighborhood of a critical parameter whose value is `e` and whose
absolute curvature is at least `τ`. -/
structure IsRegularEdge (B : Matrix p p ℝ) (A : Matrix n n ℝ) (τ e he : ℝ) : Prop where
  nhd : Set.Ioo (he - τ) (he + τ) ⊆ admD B A
  value : xtilde B A he = e
  crit : deriv (xtilde B A) he = 0
  curv : τ ≤ |deriv (deriv (xtilde B A)) he|

/-- `m̃(h) = n⁻¹ Tr (B - h I)⁻¹` for complex `h`. -/
noncomputable def mtC (n : Type*) [Fintype n] (B : Matrix p p ℝ) (h : ℂ) : ℂ :=
  ninv n * Matrix.trace (Mof B h 0)

/-- `z(h) = h + φ(m̃(h))` for complex `h`. -/
noncomputable def zt (B : Matrix p p ℝ) (A : Matrix n n ℝ) (h : ℂ) : ℂ := h + phi A (mtC n B h)

end Defs

end AnisotropicLocalLaws
