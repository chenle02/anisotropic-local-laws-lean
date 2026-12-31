import Mathlib
import ChallengeDefs.LinearAlgebra.ResolventCalculus

/-! Definitions copied from `AnisotropicLocalLaws.Resolvent.Identities` by `scripts/comparator/generate.py`. -/

open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]

/-- The index set `I₁ ∪ I₂ ∪ I₃`. -/
abbrev Idx (p n : Type*) := p ⊕ (n ⊕ n)

/-- The label `i ∈ I₁`. -/
abbrev lab1 (i : p) : Idx p n := Sum.inl i

/-- The label `μ ∈ I₂`. -/
abbrev lab2 (μ : n) : Idx p n := Sum.inr (Sum.inl μ)

/-- `1/n`. -/
noncomputable def ninv (n : Type*) [Fintype n] : ℂ := (Fintype.card n : ℂ)⁻¹

/-- `D_{μ i} = e_μ e_iᵀ + e_i e_μᵀ`. -/
abbrev Dmat (μ : n) (i : p) : Matrix (Idx p n) (Idx p n) ℂ := realEntryPerturbation μ i

/-- The projection `P₁`. -/
def P1 : Matrix (Idx p n) (Idx p n) ℂ := Matrix.fromBlocks 1 0 0 0

/-- The projection `P₂`. -/
def P2 : Matrix (Idx p n) (Idx p n) ℂ :=
  Matrix.fromBlocks 0 0 0 (Matrix.fromBlocks 1 0 0 0)

/-- The normalized covariance map, including trace and transpose channels. -/
noncomputable def Gam (K : Matrix (Idx p n) (Idx p n) ℂ) : Matrix (Idx p n) (Idx p n) ℂ :=
  ninv n • traceChannels K + ninv n • transposeChannels K

section Resolvent

variable (B : Matrix p p ℝ) (A : Matrix n n ℝ) (z : ℂ) (F : Matrix (Idx p n) (Idx p n) ℂ)

/-- `J = L(z)⁻¹`. -/
noncomputable def Jmat (Z : Matrix n p ℝ) : Matrix (Idx p n) (Idx p n) ℂ :=
  (originalPencil (B.map Complex.ofReal) (A.map Complex.ofReal) (Z.map Complex.ofReal) z)⁻¹

/-- `X = L - L₀`. -/
def Xmat (Z : Matrix n p ℝ) : Matrix (Idx p n) (Idx p n) ℂ :=
  realNoiseMatrix (Z.map Complex.ofReal)

/-- `L₀`, the pencil at `Z = 0`. -/
def L0 : Matrix (Idx p n) (Idx p n) ℂ :=
  originalPencil (B.map Complex.ofReal) (A.map Complex.ofReal) 0 z

/-- `Υ° = XJ + Γ[J]J`. -/
noncomputable def Upso (Z : Matrix n p ℝ) : Matrix (Idx p n) (Idx p n) ℂ :=
  Xmat Z * Jmat B A z Z + Gam (Jmat B A z Z) * Jmat B A z Z

/-- `Q = n⁻¹ J (F X + F Γ[J] + Γ[J F]) J`. -/
noncomputable def Qmat (Z : Matrix n p ℝ) : Matrix (Idx p n) (Idx p n) ℂ :=
  ninv n • (Jmat B A z Z * (F * Xmat Z + F * Gam (Jmat B A z Z) + Gam (Jmat B A z Z * F)) *
    Jmat B A z Z)

/-- `y_{μ i} = Tr(F D_{μ i} J)`. -/
noncomputable def ycoef (Z : Matrix n p ℝ) (μ : n) (i : p) : ℂ :=
  Matrix.trace (F * Dmat μ i * Jmat B A z Z)

variable {B A z}

end Resolvent

end AnisotropicLocalLaws
