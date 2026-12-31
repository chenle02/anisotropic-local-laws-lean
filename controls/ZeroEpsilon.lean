import AnisotropicLocalLaws.Eigenvalues.UniformNoEigenvalues

/-! This file must not compile: it asks for eigenvalue confinement at the scale `n^(-2/3)` itself,
with `ε = 0`, where the library theorem needs `0 < ε`. -/

open Filter Matrix AnisotropicLocalLaws

theorem no_eigenvalues_at_zero_epsilon {τ₀ C4 cχ τ : ℝ} {r : ℝ → ℝ → ℕ} (h0 : 0 < τ₀)
    (hc : 0 < cχ) (hτ : 0 < τ) {D : ℝ} (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{0} n, ModelAt M τ₀ C4 cχ r →
      (∀ e : Bool × Fin (detN M.B M.A), ∃ he,
        IsRegularEdge M.B M.A τ (endPt (detL M.B M.A) (detR M.B M.A) e) he) →
      M.μ.real {ω | ∀ x ∈ spectrum ℝ ((M.Z ω)ᵀ * M.A * M.Z ω + M.B),
        Metric.infDist x (detLaw M.B M.A).support < (n : ℝ) ^ (-(2 / 3 : ℝ) + 0)}ᶜ ≤
          (n : ℝ) ^ (-D) :=
  eigenvalues_near_support_uniform h0 hc hτ (by norm_num) hD
