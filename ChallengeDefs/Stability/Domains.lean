import Mathlib
import ChallengeDefs.BoundedSupport.Subdomains

/-! Definitions copied from `AnisotropicLocalLaws.Stability.Domains` by `scripts/comparator/generate.py`. -/

open Filter Finset

namespace AnisotropicLocalLaws

/-- Positive heights between `n^{-1+τ}` and `τ⁻¹`, with `|E| ≤ τ⁻¹`
and distance at least τA from each specified atom. -/
def ThetaAll (τ τA : ℝ) (Atoms : ℕ → Set ℝ) (n : ℕ) : Set ℂ :=
  {z | 0 < z.im ∧ |z.re| ≤ τ⁻¹ ∧ (n : ℝ) ^ (-1 + τ) ≤ z.im ∧ z.im ≤ τ⁻¹ ∧
    ∀ a ∈ Atoms n, τA ≤ |z.re - a|}

/-- The part of the spectral domain with real part in I. -/
def ThetaStrip (τ τA : ℝ) (Atoms I : ℕ → Set ℝ) (n : ℕ) : Set ℂ :=
  {z | z ∈ ThetaAll τ τA Atoms n ∧ z.re ∈ I n}

/-- The spectral domain restricted to real parts separated from Supp by at least τ'. -/
def ThetaOutN (τ τA τ' : ℝ) (Atoms Supp : ℕ → Set ℝ) (n : ℕ) : Set ℂ :=
  {z | z ∈ ThetaAll τ τA Atoms n ∧ ∀ x ∈ Supp n, τ' ≤ |z.re - x|}

/-- The spectral domain restricted by `|E - e_n| ≤ τ'`. -/
def ThetaEdgeN (τ τA τ' : ℝ) (Atoms : ℕ → Set ℝ) (e : ℕ → ℝ) (n : ℕ) : Set ℂ :=
  {z | z ∈ ThetaAll τ τA Atoms n ∧ |z.re - e n| ≤ τ'}

/-- The spectral domain restricted by `l_n + τ' ≤ E ≤ r_n - τ'`. -/
def ThetaBulkN (τ τA τ' : ℝ) (Atoms : ℕ → Set ℝ) (l r : ℕ → ℝ) (n : ℕ) : Set ℂ :=
  {z | z ∈ ThetaAll τ τA Atoms n ∧ (l n + τ' ≤ z.re ∧ z.re ≤ r n - τ')}

/-- The mesh `n^{-5}`. -/
noncomputable def mesh (n : ℕ) : ℝ := (n : ℝ) ^ (-5 : ℝ)

/-- The point z together with points of S on the same vertical line, above z,
whose heights are multiples of `n⁻⁵`. -/
def segSet (τ : ℝ) (S : ℕ → Set ℂ) (n : ℕ) (z : ℂ) : Set ℂ :=
  {z} ∪ {w | w ∈ S n ∧ w.re = z.re ∧ (z.im ≤ w.im ∧ w.im ≤ τ⁻¹) ∧ ∃ m : ℕ, w.im = m * mesh n}

/-- The next multiple of `h` strictly above `η`. -/
noncomputable def nextIm (h η : ℝ) : ℝ := ((⌊η / h⌋₊ + 1 : ℕ) : ℝ) * h

end AnisotropicLocalLaws
