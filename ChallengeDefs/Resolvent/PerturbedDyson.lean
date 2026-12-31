import Mathlib
import ChallengeDefs.Resolvent.Identities

/-! Definitions copied from `AnisotropicLocalLaws.Resolvent.PerturbedDyson` by `scripts/comparator/generate.py`. -/

open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]

/-- A real matrix seen as a complex one. -/
abbrev cx {k l : Type*} (M : Matrix k l ℝ) : Matrix k l ℂ := M.map Complex.ofReal

/-- `R(u) = (I + uA)⁻¹`. -/
noncomputable def Rof (A : Matrix n n ℝ) (u : ℂ) : Matrix n n ℂ := (1 + u • cx A)⁻¹

/-- `φ(u) = n⁻¹ Tr(A (I + uA)⁻¹)`. -/
noncomputable def phi (A : Matrix n n ℝ) (u : ℂ) : ℂ := ninv n * Matrix.trace (cx A * Rof A u)

/-- `(B + (q - z) I)⁻¹`. -/
noncomputable def Mof (B : Matrix p p ℝ) (z q : ℂ) : Matrix p p ℂ := (cx B + (q - z) • 1)⁻¹

/-- A positive-imaginary scalar fixed point of the normalized physical trace map. -/
def SolvesDyson (B : Matrix p p ℝ) (A : Matrix n n ℝ) (z m : ℂ) : Prop :=
  0 < m.im ∧ m = ninv n * Matrix.trace (Mof B z (phi A m))

/-- The block diagonal proxy with independent scalar parameters `m` and `q`. -/
noncomputable def PiOf (B : Matrix p p ℝ) (A : Matrix n n ℝ) (z m q : ℂ) :
    Matrix (Idx p n) (Idx p n) ℂ :=
  Matrix.fromBlocks (Mof B z q) 0 0
    (Matrix.fromBlocks (-(cx A * Rof A m)) (Rof A m) (Rof A m) (m • Rof A m))

/-- `Γ_d`. -/
noncomputable def Gamd (K : Matrix (Idx p n) (Idx p n) ℂ) : Matrix (Idx p n) (Idx p n) ℂ :=
  ninv n • traceChannels K

/-- `Γ_o`. -/
noncomputable def Gamo (K : Matrix (Idx p n) (Idx p n) ℂ) : Matrix (Idx p n) (Idx p n) ℂ :=
  ninv n • transposeChannels K

/-- `diag(a I_p, b I_n, 0)`. -/
def diag3 (a b : ℂ) : Matrix (Idx p n) (Idx p n) ℂ :=
  Matrix.fromBlocks (a • 1) 0 0 (Matrix.fromBlocks (b • 1) 0 0 0)

/-- `K_{[11]}`. -/
abbrev blk11 (K : Matrix (Idx p n) (Idx p n) ℂ) : Matrix p p ℂ := K.submatrix lab1 lab1

/-- `K_{[22]}`. -/
abbrev blk22 (K : Matrix (Idx p n) (Idx p n) ℂ) : Matrix n n ℂ := K.submatrix lab2 lab2

section

variable (B : Matrix p p ℝ) (A : Matrix n n ℝ) (z : ℂ)

variable {B A z}

/-- The deterministic equivalent `Π(z)`, with `q = φ(m)`. -/
noncomputable def Pimat (B : Matrix p p ℝ) (A : Matrix n n ℝ) (z m : ℂ) :
    Matrix (Idx p n) (Idx p n) ℂ := PiOf B A z m (phi A m)

variable (B A z)

/-- `m_n = n⁻¹ Tr J_{[11]}`. -/
noncomputable def mn (Z : Matrix n p ℝ) : ℂ := ninv n * Matrix.trace (blk11 (Jmat B A z Z))

/-- `q_n = -n⁻¹ Tr J_{[22]}`. -/
noncomputable def qn (Z : Matrix n p ℝ) : ℂ := -(ninv n * Matrix.trace (blk22 (Jmat B A z Z)))

/-- The forcing `X*J + Gamd[J]*J` using only the trace covariance channels. -/
noncomputable def Ups (Z : Matrix n p ℝ) : Matrix (Idx p n) (Idx p n) ℂ :=
  Xmat Z * Jmat B A z Z + Gamd (Jmat B A z Z) * Jmat B A z Z

/-- The block proxy evaluated at the empirical scalars `mn` and `qn`. -/
noncomputable def Pitilde (Z : Matrix n p ℝ) : Matrix (Idx p n) (Idx p n) ℂ :=
  PiOf B A z (mn B A z Z) (qn B A z Z)

variable {B A z}

variable [Nonempty p] [Nonempty n]

/-- The scalar fixed-point residual `u` minus the normalized physical trace map at `u`. -/
noncomputable def Resid (B : Matrix p p ℝ) (A : Matrix n n ℝ) (u z : ℂ) : ℂ :=
  u - ninv n * Matrix.trace (Mof B z (phi A u))

end

end AnisotropicLocalLaws
