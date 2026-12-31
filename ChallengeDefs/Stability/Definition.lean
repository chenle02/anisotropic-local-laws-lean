import Mathlib
import ChallengeDefs.Dyson.LimitingMeasure
import ChallengeDefs.Stability.Segments

/-! Definitions copied from `AnisotropicLocalLaws.Stability.Definition` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Set Topology

open scoped Matrix Matrix.Norms.L2Operator BigOperators

open AnisotropicLocalLaws.StieltjesTransform (stieltjes)

open AnisotropicLocalLaws.EmpiricalMeasure (empiricalMeasure)

namespace AnisotropicLocalLaws

/-- On the upper half plane, u is y times the Stieltjes transform of a probability measure. -/
def IsStieltjesOf (y : ℝ) (u : ℂ → ℂ) : Prop :=
  ∃ F : Measure ℝ, IsProbabilityMeasure F ∧ ∀ w : ℂ, 0 < w.im → u w = (y : ℂ) * stieltjes F w

section Matrix

variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ}

/-- Both scalar-system matrices are invertible and
`|u - n⁻¹ Tr (B + (φ(u) - z)I)⁻¹| ≤ δ`. -/
def ResidLe (B : Matrix p p ℝ) (A : Matrix n n ℝ) (u z : ℂ) (δ : ℝ) : Prop :=
  IsUnit (1 + u • cx A) ∧ IsUnit (cx B + (phi A u - z) • (1 : Matrix p p ℂ)) ∧
    ‖Resid B A u z‖ ≤ δ

end Matrix

/-- On S, δ lies between `N⁻²` and `(log N)⁻¹` and is nonincreasing in height
along each vertical line. -/
def AdmOn (S : Set ℂ) (N : ℕ) (δ : ℂ → ℝ) : Prop :=
  (∀ z ∈ S, (N : ℝ) ^ (-2 : ℝ) ≤ δ z ∧ δ z ≤ (Real.log N)⁻¹) ∧
    ∀ z ∈ S, ∀ w ∈ S, z.re = w.re → z.im ≤ w.im → δ w ≤ δ z

/-- For every Stieltjes transform u of mass `p/n` and every admissible δ,
residual bounds along the discrete segment above z imply
`|u(z) - m(z)| ≤ C₀ δ(z)/(g(z) + √δ(z))`. -/
def GStableAt {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
    (B : Matrix p p ℝ) (A : Matrix n n ℝ) (τ : ℝ) (S : ℕ → Set ℂ) (N : ℕ) (g : ℂ → ℝ)
    (C0 : ℝ) : Prop :=
  ∀ u : ℂ → ℂ, IsStieltjesOf ((Fintype.card p : ℝ) / Fintype.card n) u →
    ∀ δ : ℂ → ℝ, AdmOn (S N) N δ → ∀ z ∈ S N,
      (∀ w ∈ segSet τ S N z, ResidLe B A (u w) w (δ w)) →
        ‖u z - mdet B A z‖ ≤ C0 * δ z / (g z + √(δ z))

/-- The function g is positive on each domain, and a common constant `C₀ ≥ 1`
gives stability on all sufficiently large domains in the sequence. -/
def GStableOn (p : ℕ → ℕ) (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (A : ∀ n, Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (S : ℕ → Set ℂ) (g : ℕ → ℂ → ℝ) : Prop :=
  (∀ n, ∀ z ∈ S n, 0 < g n z) ∧
    ∃ C0 : ℝ, 1 ≤ C0 ∧ ∃ n0 : ℕ, ∀ n, n0 ≤ n → GStableAt (B n) (A n) τ S n (g n) C0

/-- Stability on the spectral strip whose real parts belong to the sets I. -/
def GStable (p : ℕ → ℕ) (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (A : ∀ n, Matrix (Fin n) (Fin n) ℝ) (τ τA : ℝ) (Atoms I : ℕ → Set ℝ) (g : ℕ → ℂ → ℝ) : Prop :=
  GStableOn p B A τ (ThetaStrip τ τA Atoms I) g

end AnisotropicLocalLaws
