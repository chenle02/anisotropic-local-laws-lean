import AnisotropicLocalLaws.Component.RegularBulk
import AnisotropicLocalLaws.Stability.Segments

/-! # Inclusion of the finite-size bulk domain

`thetaBulkN_subset` places the finite-size spectral bulk domain inside the deterministic
bulk domain for every size and atom exclusion set.
-/

open Filter Finset

namespace AnisotropicLocalLaws

/-- `Θ^bulk_k(τ, τ', n) ⊂ Θ̃^bulk_k(τ, τ')`. -/
theorem thetaBulkN_subset (τ τA τ' : ℝ) (Atoms : ℕ → Set ℝ) (l r : ℕ → ℝ) (n : ℕ) :
    ThetaBulkN τ τA τ' Atoms l r n ⊆ ThetaBulk (l n) (r n) τ τ' :=
  fun _ hz => ⟨hz.1.2.1, hz.2, hz.1.1, hz.1.2.2.2.1⟩

end AnisotropicLocalLaws
