import Mathlib
import ChallengeDefs.BoundedSupport.SelfImprovingDomain

/-! Definitions copied from `AnisotropicLocalLaws.Fluctuation.StochasticEstimate` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Finset

open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u v

namespace AnisotropicLocalLaws

/-- A spectral label, a choice of resolvent or its conjugate, two
deterministic unit-ball vectors, and two deterministic unit-ball matrix factors. -/
structure PBOne (U : ℕ → Type*) (p : ℕ → ℕ) (n : ℕ) where
  /-- the label of the spectral parameter -/
  u : U n
  /-- `J₁ = J` or `J̄` -/
  c : Bool
  /-- the vector `x` -/
  x : Ball p n
  /-- the vector `y` -/
  y : Ball p n
  /-- the matrix `F₁` -/
  F₁ : MBall p n
  /-- the matrix `F₂` -/
  F₂ : MBall p n

/-- A spectral label, two choices of resolvent or conjugate, two
deterministic unit-ball vectors, and three deterministic unit-ball matrix factors. -/
structure PBTwo (U : ℕ → Type*) (p : ℕ → ℕ) (n : ℕ) where
  /-- the label of the spectral parameter -/
  u : U n
  /-- `J₁ = J` or `J̄` -/
  c₁ : Bool
  /-- `J₂ = J` or `J̄` -/
  c₂ : Bool
  /-- the vector `x` -/
  x : Ball p n
  /-- the vector `y` -/
  y : Ball p n
  /-- the matrix `F₁` -/
  F₁ : MBall p n
  /-- the matrix `F₂` -/
  F₂ : MBall p n
  /-- the matrix `F₃` -/
  F₃ : MBall p n

/-- A spectral label, three choices of resolvent or conjugate, two
deterministic unit-ball vectors, and four deterministic unit-ball matrix factors. -/
structure PBThree (U : ℕ → Type*) (p : ℕ → ℕ) (n : ℕ) where
  /-- the label of the spectral parameter -/
  u : U n
  /-- `J₁ = J` or `J̄` -/
  c₁ : Bool
  /-- `J₂ = J` or `J̄` -/
  c₂ : Bool
  /-- `J₃ = J` or `J̄` -/
  c₃ : Bool
  /-- the vector `x` -/
  x : Ball p n
  /-- the vector `y` -/
  y : Ball p n
  /-- the matrix `F₁` -/
  F₁ : MBall p n
  /-- the matrix `F₂` -/
  F₂ : MBall p n
  /-- the matrix `F₃` -/
  F₃ : MBall p n
  /-- the matrix `F₄` -/
  F₄ : MBall p n

end AnisotropicLocalLaws
