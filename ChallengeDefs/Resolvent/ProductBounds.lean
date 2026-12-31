import Mathlib
import ChallengeDefs.Probability.StochasticDomination
import ChallengeDefs.Resolvent.Ward

/-! Definitions copied from `AnisotropicLocalLaws.Resolvent.ProductBounds` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter

open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

/-- The labels at size `n`. -/
abbrev Ix (p : ℕ → ℕ) (n : ℕ) := Idx (Fin (p n)) (Fin n)

/-- Deterministic complex vectors of Euclidean norm at most `1`. -/
abbrev Ball (p : ℕ → ℕ) (n : ℕ) := {x : Ix p n → ℂ // vectorEnergy x ≤ 1}

/-- Deterministic matrices of operator norm at most `1`. -/
abbrev MBall (p : ℕ → ℕ) (n : ℕ) := {F : Matrix (Ix p n) (Ix p n) ℂ // ‖F‖ ≤ 1}

/-- Symmetric data with bounded norm and aspect ratio, deterministic comparison
norm and imaginary-part bounds, and an initial anisotropic error profile.
The field `norm_Z` requires a high-probability bound on the norm of `Z`. -/
structure Standing {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    {U : ℕ → Type*} (p : ℕ → ℕ) (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (A : ∀ n, Matrix (Fin n) (Fin n) ℝ) (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ)
    (z : ∀ n, U n → ℂ) (PiD : ∀ n, U n → Matrix (Ix p n) (Ix p n) ℂ)
    (im_m φ : ∀ n, U n → ℝ) (K : ℝ) : Prop where
  one_le : 1 ≤ K
  symm_B : ∀ n, (B n)ᵀ = B n
  symm_A : ∀ n, (A n)ᵀ = A n
  im_z : ∀ n u, 0 < (z n u).im
  aspect : ∀ n, (p n : ℝ) ≤ K * n
  norm_A : ∀ n, ‖(A n).map Complex.ofReal‖ ≤ K
  phi_nonneg : ∀ n u, 0 ≤ φ n u
  im_lower : ∀ n u, (z n u).im ≤ K * im_m n u
  norm_Pi : ∀ n u, ‖PiD n u‖ ≤ K
  im_Pi : ∀ n u, ‖matrixImaginaryPart (PiD n u)‖ ≤ K * im_m n u
  norm_Z : WHP μ fun n => {ω | ‖(Z n ω).map Complex.ofReal‖ ≤ K}
  close : ODomMat μ (fun n u ω => Jmat (B n) (A n) (z n u) (Z n ω) - PiD n u)
    (fun n u _ => φ n u)

/-- The ratio `(im_m + φ)/Im z`, used as the resolvent energy scale. -/
noncomputable def nrho {U : ℕ → Type*} (z : ∀ n, U n → ℂ) (im_m φ : ∀ n, U n → ℝ)
    (n : ℕ) (u : U n) : ℝ := (im_m n u + φ n u) / (z n u).im

section StandingBounds

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {U : ℕ → Type*} {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {z : ∀ n, U n → ℂ} {PiD : ∀ n, U n → Matrix (Ix p n) (Ix p n) ℂ}
  {im_m φ : ∀ n, U n → ℝ} {K : ℝ}

variable [∀ n, IsProbabilityMeasure (μ n)]

/-- `J` or its entrywise conjugate. -/
noncomputable def Standing.Jc {n : ℕ} (c : Bool) (J : Matrix (Ix p n) (Ix p n) ℂ) :
    Matrix (Ix p n) (Ix p n) ℂ := if c then J.map (starRingEnd ℂ) else J

end StandingBounds

end AnisotropicLocalLaws
