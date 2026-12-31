import Mathlib
import ChallengeDefs.Stability.Domains

/-! Definitions copied from `AnisotropicLocalLaws.Stability.Segments` by `scripts/comparator/generate.py`. -/

open Filter Finset

namespace AnisotropicLocalLaws

/-- The labels of the domain `S` for `n ≥ N`: its points. -/
abbrev DomLab (N : ℕ) (S : ℕ → Set ℂ) (n : ℕ) : Type := {z : ℂ // N ≤ n ∧ z ∈ S n}

end AnisotropicLocalLaws
