import AnisotropicLocalLaws.Dyson.GapImage

/-! # Covariance parameters and regular edges

`kyS` rescales the population eigenvalues, and `kyF` defines the scalar covariance map.
`KYEdge` describes a nondegenerate critical point separated from other critical values
and positive population poles.
-/

open scoped Matrix Matrix.Norms.L2Operator BigOperators Topology

namespace AnisotropicLocalLaws

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}

/-- The eigenvalues of `(p / Fintype.card n) • A`, listed with multiplicity. -/
noncomputable def kyS (p : ℕ) (hA : Aᵀ = A) (i : Fin (Fintype.card n)) : ℝ :=
  (p : ℝ) / Fintype.card n * eigList hA i

/-- The scalar map `-1/x + p⁻¹ ∑ sᵢ/(1 + x sᵢ)` for the scaled population eigenvalues. -/
noncomputable def kyF (p : ℕ) (hA : Aᵀ = A) (x : ℝ) : ℝ :=
  -1 / x + (p : ℝ)⁻¹ * ∑ i, kyS p hA i / (1 + x * kyS p hA i)

/-- A nonzero admissible critical point with nonzero curvature, value at least `τ`,
and separation by `τ` from other critical values and positive population poles. -/
structure KYEdge (p : ℕ) (hA : Aᵀ = A) (τ x a : ℝ) : Prop where
  nonzero : x ≠ 0
  admissible : ∀ i, 1 + x * kyS p hA i ≠ 0
  value : kyF p hA x = a
  crit : deriv (kyF p hA) x = 0
  nondegenerate : deriv (deriv (kyF p hA)) x ≠ 0
  positive : τ ≤ a
  separated : ∀ x' : ℝ, x' ≠ 0 → (∀ i, 1 + x' * kyS p hA i ≠ 0) →
    deriv (kyF p hA) x' = 0 → x' ≠ x → τ ≤ |kyF p hA x' - a|
  poles : ∀ i, 0 < kyS p hA i → τ ≤ |x + (kyS p hA i)⁻¹|

/-- Decreasing the separation parameter preserves the regular-edge conditions. -/
theorem KYEdge.mono {p : ℕ} {hA : Aᵀ = A} {τ τ' x a : ℝ}
    (H : KYEdge p hA τ x a) (hτ : τ' ≤ τ) : KYEdge p hA τ' x a :=
  { H with
    positive := hτ.trans H.positive
    separated := fun x' h0 hd hc hn => hτ.trans (H.separated x' h0 hd hc hn)
    poles := fun i hi => hτ.trans (H.poles i hi) }

end AnisotropicLocalLaws
