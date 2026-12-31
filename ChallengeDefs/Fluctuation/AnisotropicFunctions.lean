import Mathlib
import ChallengeDefs.Fluctuation.AveragedCentered

/-! Definitions copied from `AnisotropicLocalLaws.Fluctuation.AnisotropicFunctions` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Finset ProbabilityTheory

open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section Fam

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {U : ℕ → Type*} {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {z : ∀ n, U n → ℂ} {PiD : ∀ n, U n → Matrix (Ix p n) (Ix p n) ℂ}
  {im_m φ : ∀ n, U n → ℝ} {K : ℝ} {χ : ℕ → ℝ} {C4 cχ KL : ℝ}

/-- The index of the anisotropic bound: the spectral parameter and two vectors in the unit ball. -/
abbrev Ux (U : ℕ → Type*) (p : ℕ → ℕ) (n : ℕ) := U n × (Ball p n × Ball p n)

section Defs

variable (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ) (A : ∀ n, Matrix (Fin n) (Fin n) ℝ)
  (z : ∀ n, U n → ℂ)

/-- `w_{μi} = (D_{μi} J)_{xy}` as a function of the matrix. -/
noncomputable def HAU (n : ℕ) (v : Ux U p n) (s : Sx p n) (M : Matrix (Fin n) (Fin (p n)) ℝ) : ℂ :=
  v.2.1.1 ⬝ᵥ ((Dmat s.1 s.2 * Jmat (B n) (A n) (z n v.1) M) *ᵥ v.2.2.1)

/-- `Υ°_{xy}` as a function of the matrix. -/
noncomputable def HYU (n : ℕ) (v : Ux U p n) (M : Matrix (Fin n) (Fin (p n)) ℝ) : ℂ :=
  v.2.1.1 ⬝ᵥ (Upso (B n) (A n) (z n v.1) M *ᵥ v.2.2.1)

variable (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ)

/-- `w_{μi}` along the entry. -/
noncomputable def aU (n : ℕ) (v : Ux U p n) (s : Sx p n) (ω : Ω n) (r : ℝ) : ℂ :=
  HAU B A z n v s (replaceRealEntry (Z n ω) s.1 s.2 r)

/-- `Υ°_{xy}` along the entry. -/
noncomputable def yU (n : ℕ) (v : Ux U p n) (s : Sx p n) (ω : Ω n) (r : ℝ) : ℂ :=
  HYU B A z n v (replaceRealEntry (Z n ω) s.1 s.2 r)

/-- `Υ°_{xy}`. -/
noncomputable def Uv (n : ℕ) (v : Ux U p n) (ω : Ω n) : ℂ := HYU B A z n v (Z n ω)

/-- `(Γ[J] J)_{xy}`. -/
noncomputable def GU (n : ℕ) (v : Ux U p n) (ω : Ω n) : ℂ :=
  v.2.1.1 ⬝ᵥ ((Gam (Jmat (B n) (A n) (z n v.1) (Z n ω)) * Jmat (B n) (A n) (z n v.1) (Z n ω)) *ᵥ
    v.2.2.1)

end Defs

variable [∀ n, IsProbabilityMeasure (μ n)]

end Fam

end AnisotropicLocalLaws
