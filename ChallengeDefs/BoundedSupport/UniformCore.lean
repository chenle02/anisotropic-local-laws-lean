import Mathlib
import ChallengeDefs.BoundedSupport.BulkAndExterior
import ChallengeDefs.BoundedSupport.DeterministicSequences
import ChallengeDefs.LocalLaw.UniformCore

/-! Definitions copied from `AnisotropicLocalLaws.BoundedSupport.UniformCore` by `scripts/comparator/generate.py`. -/

open MeasureTheory ProbabilityTheory Filter Set Metric

open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

/-- Finite-size symmetry, norm and aspect ratio bounds, independent entry moments,
and almost sure support bounds, with identically distributed or interpolated entry laws. -/
structure TruncAt {n : ℕ} (M : RowModel.{u} n) (τ₀ C4 cχ : ℝ) : Prop where
  symm_B : M.Bᵀ = M.B
  symm_A : M.Aᵀ = M.A
  norm_A_low : 1 ≤ n → τ₀ ≤ ‖cx M.A‖
  norm_A : ‖cx M.A‖ ≤ τ₀⁻¹
  norm_B : ‖cx M.B‖ ≤ τ₀⁻¹
  aspect_low : τ₀ * n ≤ M.p
  aspect : (M.p : ℝ) ≤ τ₀⁻¹ * n
  C4_nonneg : 0 ≤ C4
  entry : ∀ a b, NormalizedEntry M.μ (fun ω => M.Z ω a b) n C4
  indep : iIndepFun (fun (q : Fin n × Fin M.p) ω => M.Z ω q.1 q.2) M.μ
  bdd : ∀ᵐ ω ∂M.μ, ∀ a b, |M.Z ω a b| ≤ M.χ
  low : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ M.χ
  up : M.χ ≤ (n : ℝ) ^ (-cχ)
  shape : (∀ q q' : Fin n × Fin M.p,
      IdentDistrib (fun ω => M.Z ω q.1 q.2) (fun ω => M.Z ω q'.1 q'.2) M.μ M.μ) ∨
    ∃ (Z₁ Z₂ : M.Ω → Matrix (Fin n) (Fin M.p) ℝ) (i₀ : Fin n) (j₀ : Fin M.p),
      IidAS M.μ n M.p Z₁ M.χ C4 ∧ IidAS M.μ n M.p Z₂ M.χ C4 ∧
        ∀ ω, M.Z ω = interpM (Z₁ ω) (Z₂ ω) i₀ j₀

/-- The improved scalar profile at initial scale `χ + PsiM` for one model and point. -/
noncomputable def PhiM {n : ℕ} (M : RowModel.{u} n) (z : ℂ) : ℝ :=
  PhiT (fun _ (_ : Unit) => z) (fun _ _ => (mdet M.B M.A z).im)
    (fun _ _ => M.χ + PsiM M z) (fun _ => M.χ) n ()

/-- An averaged resolvent error tail bound at one size and spectral point. -/
def TruncAvgAt {n : ℕ} (M : RowModel.{u} n) (ε D : ℝ) (z : ℂ) (b : ℝ) : Prop :=
  M.μ.real {ω | (n : ℝ) ^ ε * b < ‖mn M.B M.A z (M.Z ω) - mdet M.B M.A z‖} ≤
    (n : ℝ) ^ (-D)

/-- The anisotropic and two averaged local-law tail bounds at one size and point. -/
def BddLawsAt {n : ℕ} (M : RowModel.{u} n) (ε D : ℝ) (z : ℂ) (g : ℝ) : Prop :=
  TruncAvgAt M ε D z (PhiM M z ^ 2 / (g + PhiM M z)) ∧
    TruncAvgAt M ε D z (M.χ ^ 2 / (g + M.χ) + ((n : ℝ) * z.im)⁻¹) ∧
    ∀ x y, AnisoBound M ε D z x y

/-- The averaged error scale using distance to the actual deterministic support endpoints. -/
noncomputable def PsiAvM {n : ℕ} (M : RowModel.{u} n) (z : ℂ) : ℝ :=
  M.χ ^ 2 / (√(infDist z.re (detEdges M.B M.A) + z.im) + M.χ) +
    ((n : ℝ) * z.im)⁻¹

/-- The anisotropic and common averaged local-law tail bounds for one model and point. -/
def TruncLawsAt {n : ℕ} (M : RowModel.{u} n) (ε D : ℝ) (z : ℂ) : Prop :=
  (∀ x y, AnisoBound M ε D z x y) ∧ TruncAvgAt M ε D z (PsiAvM M z)

end AnisotropicLocalLaws
