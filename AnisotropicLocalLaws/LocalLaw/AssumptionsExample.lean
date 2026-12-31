import AnisotropicLocalLaws.LocalLaw.Assumptions

/-! # Uniform probability estimates for transposed models

`RowModel.transposed` transposes the random matrix and rescales it by √(n/p).
`transposed_uniform` transfers a sequencewise high probability statement to these
models, uniformly over deterministic matrices, when the transposed model satisfies
the standing assumptions and its row number is bounded below by a multiple of n.
-/

open MeasureTheory Filter
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

/-- Transpose and rescale the random matrix by √(n/p), exchange its dimensions,
and use A′ and B′ on the original probability space. -/
noncomputable def RowModel.transposed {n : ℕ} (M : RowModel.{u} n)
    (A' : Matrix (Fin M.p) (Fin M.p) ℝ) (B' : Matrix (Fin n) (Fin n) ℝ) : RowModel.{u} M.p where
  Ω := M.Ω
  μ := M.μ
  p := n
  B := B'
  A := A'
  Z := fun ω => √((n : ℝ) / M.p) • (M.Z ω)ᵀ
  χ := √((n : ℝ) / M.p) * M.χ

/-- A sequencewise high probability estimate is uniform over admissible transposed
models and the choices of deterministic matrices, with failure bound n⁻ᴰ. -/
theorem transposed_uniform {τ₀ τ₁ C4 cχ : ℝ} (hτ : 0 < τ₀) (hτ1 : τ₀ ≤ 1) (hτ₁ : 0 < τ₁)
    (hτ₁1 : τ₁ ≤ 1) (hC4 : 1 ≤ C4) (hc : 0 < cχ) (hc2 : cχ ≤ 1 / 2) (r : ℝ → ℝ → ℕ)
    {Ξ : ∀ n (M : RowModel.{u} n), Set M.Ω}
    (h : ∀ s : ∀ n, RowModel.{u} n, (∀ n, ModelAt (s n) τ₁ C4 cχ r) →
      WHP (fun n => (s n).μ) (fun n => Ξ n (s n))) {D : ℝ} (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ (M : RowModel.{u} n) (A' : Matrix (Fin M.p) (Fin M.p) ℝ)
      (B' : Matrix (Fin n) (Fin n) ℝ), τ₀ * n ≤ M.p → ModelAt (M.transposed A' B') τ₁ C4 cχ r →
      M.μ.real (Ξ M.p (M.transposed A' B'))ᶜ ≤ (n : ℝ) ^ (-D) := by
  filter_upwards [(model_uwhp hτ₁ hτ₁1 hC4 hc hc2 r h).second_size
    ((one_le_inv₀ hτ).mpr hτ1) hD] with n hn M A' B' hp hM
  exact hn M.p ((le_inv_mul_iff₀ hτ).mpr hp) (M.transposed A' B') hM

end AnisotropicLocalLaws
