import AnisotropicLocalLaws.LocalLaw.UniformFullSpectrum

/-! This file must not compile: it states the local law on the full spectral domain without the
hypothesis that every edge is regular, and offers the library theorem as its proof. -/

open Filter AnisotropicLocalLaws

theorem full_spectrum_without_regular_edges {τ₀ C4 cχ τ τA : ℝ} {r : ℝ → ℝ → ℕ} {c : ℝ → ℝ}
    (h0 : 0 < τ₀) (h01 : τ₀ < 1) (hc : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ < 1) (hτA : 0 < τA)
    {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{0} n, ModelAt M τ₀ C4 cχ r →
      (∀ k, RegBulk M.B M.A (detL M.B M.A k) (detR M.B M.A k) τ c) →
      ∀ z ∈ ThetaAllM M τ τA, BothLaws M ε D z :=
  full_spectrum_uniform h0 h01 hc hτ hτ1 hτA hε hD
