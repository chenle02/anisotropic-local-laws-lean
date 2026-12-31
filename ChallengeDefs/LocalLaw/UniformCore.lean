import Mathlib
import ChallengeDefs.Comparison.MatchedLaw
import ChallengeDefs.Dyson.SupportDecomposition
import ChallengeDefs.Eigenvalues.Atoms

/-! Definitions copied from `AnisotropicLocalLaws.LocalLaw.UniformCore` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Set

open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u v

namespace AnisotropicLocalLaws

/-- The control scale `Ψ(z) = √(Im m(z)/(nη)) + 1/(nη)` for a model at one size. -/
noncomputable def PsiM {n : ℕ} (M : RowModel.{u} n) (z : ℂ) : ℝ :=
  √((n : ℝ)⁻¹ * ((mdet M.B M.A z).im / z.im)) + ((n : ℝ) * z.im)⁻¹

/-- The probability that the bilinear error on real vectors exceeds
`n^ε (χ + Ψ(z)) ‖x‖ ‖y‖` is at most n⁻ᴰ. -/
def AnisoBound {n : ℕ} (M : RowModel.{u} n) (ε D : ℝ) (z : ℂ)
    (x y : Idx (Fin M.p) (Fin n) → ℝ) : Prop :=
  M.μ.real {ω | (n : ℝ) ^ ε * ((M.χ + PsiM M z) * (√(∑ a, x a ^ 2) * √(∑ a, y a ^ 2))) <
      ‖(fun a => (x a : ℂ)) ⬝ᵥ (Jmat M.B M.A z (M.Z ω) -
        Pimat M.B M.A z (mdet M.B M.A z)).mulVec (fun a => (y a : ℂ))‖} ≤ (n : ℝ) ^ (-D)

/-- The probability that the averaged error exceeds `n^ε/(nη)` is at most n⁻ᴰ. -/
def AvgBound {n : ℕ} (M : RowModel.{u} n) (ε D : ℝ) (z : ℂ) : Prop :=
  M.μ.real {ω | (n : ℝ) ^ ε * ((n : ℝ) * z.im)⁻¹ <
      ‖mn M.B M.A z (M.Z ω) - mdet M.B M.A z‖} ≤ (n : ℝ) ^ (-D)

/-- Both estimates at the point `z`: the anisotropic one for all real vectors, and the averaged
one. -/
def BothLaws {n : ℕ} (M : RowModel.{u} n) (ε D : ℝ) (z : ℂ) : Prop :=
  (∀ x y, AnisoBound M ε D z x y) ∧ AvgBound M ε D z

/-- The exterior domain for one model and a specified excluded atom set. -/
def ThetaExtM {n : ℕ} (M : RowModel.{u} n) (τ τA τ' : ℝ) (At : Set ℝ) : Set ℂ :=
  ThetaOutN τ τA τ' (fun _ => At) (fun _ => (detLaw M.B M.A).support) n

/-- The edge domain at size n around x, with a specified excluded atom set. -/
def ThetaEdgeM (n : ℕ) (τ τA τ' : ℝ) (At : Set ℝ) (x : ℝ) : Set ℂ :=
  ThetaEdgeN τ τA τ' (fun _ => At) (fun _ => x) n

/-- The bulk domain at size n for `(l, r)`, with a specified excluded atom set. -/
def ThetaBulkM (n : ℕ) (τ τA τ' : ℝ) (At : Set ℝ) (l r : ℝ) : Set ℂ :=
  ThetaBulkN τ τA τ' (fun _ => At) (fun _ => l) (fun _ => r) n

/-- The full spectral domain for one model with its deterministic atoms excluded. -/
def ThetaAllM {n : ℕ} (M : RowModel.{u} n) (τ τA : ℝ) : Set ℂ :=
  ThetaAll τ τA (fun _ => (detAtoms M.B M.A : Set ℝ)) n

/-- **The labels of a family of spectral domains**: a datum `dat` with the property `G` (an edge,
an interval, a set of atoms) and a point `pt` of its domain `S dat`. -/
structure SpecLab {X : Type v} (G : X → Prop) (S : X → Set ℂ) : Type v where
  /-- The datum that selects the domain. -/
  dat : X
  /-- The spectral parameter. -/
  pt : ℂ
  adm : G dat
  mem : pt ∈ S dat

/-- Uniform stochastic domination of the bilinear error at scale χ + Ψ and the
averaged error at scale `1/(nη)`, over admissible models, data, points, and real vectors. -/
def ULaws (Adm : ∀ n, RowModel.{u} n → Prop) {X : Type v} (G : ∀ n, RowModel.{u} n → X → Prop)
    (S : ∀ n, RowModel.{u} n → X → Set ℂ) : Prop :=
  USDom Adm (U := fun n M => SpecLab (G n M) (S n M) × (Idx (Fin M.p) (Fin n) → ℝ) ×
        (Idx (Fin M.p) (Fin n) → ℝ))
      (fun _ M u ω => ‖(fun a => (u.2.1 a : ℂ)) ⬝ᵥ (Jmat M.B M.A u.1.pt (M.Z ω) -
        Pimat M.B M.A u.1.pt (mdet M.B M.A u.1.pt)).mulVec (fun a => (u.2.2 a : ℂ))‖)
      (fun _ M u _ => (M.χ + PsiM M u.1.pt) * (√(∑ a, u.2.1 a ^ 2) * √(∑ a, u.2.2 a ^ 2))) ∧
    USDom Adm (U := fun n M => SpecLab (G n M) (S n M))
      (fun _ M u ω => ‖mn M.B M.A u.pt (M.Z ω) - mdet M.B M.A u.pt‖)
      (fun n _ u _ => ((n : ℝ) * u.pt.im)⁻¹)

end AnisotropicLocalLaws
