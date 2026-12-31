import AnisotropicLocalLaws.Fluctuation.QuadraticBound
import AnisotropicLocalLaws.Probability.ScalarExpansion

/-! # Cumulant expansion and quadratic fluctuation bounds

`cumulant_expansion` bounds the remainder for a centered bounded real variable.
`Entries.cumExp` supplies the expansion for truncated matrix entries.
`Q_bounds_ii` and `Model.Q_bounds_ii` bound bilinear quadratic fluctuations
by `(1 + φ)⁴ (χ + √rho2)³`.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace AnisotropicLocalLaws

section One
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- For a centered variable bounded by `χ` and a smooth complex-valued
function, the cumulant remainder through order `l` is at most
`hkrConst l * E |ξ|^(l + 2) * M`, where `M` bounds the next derivative. -/
theorem cumulant_expansion {ξ : Ω → ℝ} {χ : ℝ} (hχ : 0 ≤ χ) (hm : Measurable ξ)
    (hb : ∀ ω, |ξ ω| ≤ χ) (hc : ∫ ω, ξ ω ∂μ = 0) (l : ℕ) {f : ℝ → ℂ}
    (hf : ∀ k : ℕ, ContDiff ℝ k f) {M : ℝ}
    (hM : ∀ t, |t| ≤ χ → ‖iteratedDeriv (l + 1) f t‖ ≤ M) :
    ‖(∫ ω, (ξ ω : ℂ) * f (ξ ω) ∂μ) - ∑ k ∈ Finset.Icc 1 l,
        ((CumulantRecursion.cumulant (k + 1) ξ μ / (k.factorial : ℝ) : ℝ) : ℂ) *
          ∫ ω, iteratedDeriv k f (ξ ω) ∂μ‖ ≤
      PowerCounting.hkrConst l * (∫ ω, |ξ ω| ^ (l + 2) ∂μ) * M := by
  have h := ScalarExpansion.scalar_expansion μ ξ χ M hχ hm hb l f hf hM
  rwa [ScalarExpansion.centered_sum_ae μ ξ hm.aestronglyMeasurable χ hb hc l] at h

end One

section Final
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {U : ℕ → Type*} {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {z : ∀ n, U n → ℂ} {PiD : ∀ n, U n → Matrix (Ix p n) (Ix p n) ℂ}
  {im_m φ : ∀ n, U n → ℝ} {K : ℝ} {χ : ℕ → ℝ} {C4 cχ KL : ℝ}

theorem Entries.cumExp (E : Entries μ p Z χ C4 cχ) : CumExp μ p Z χ := fun n s l _f hf _m hm =>
  cumulant_expansion (E.χ_nonneg n) (E.meas n s.1 s.2) (E.law n s.1 s.2).bdd
    (E.law n s.1 s.2).mean l hf hm

/-- Under `QAss`, the bilinear quadratic fluctuation is stochastically
dominated by `(1 + φ)⁴ (χ + √rho2)³`. -/
theorem Q_bounds_ii (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) :
    SDom μ (fun n (v : Vx U p n) ω => ‖Qxy B A Z z n v ω‖)
      (fun n v _ => (1 + φ n v.1) ^ 4 * (χ n + √(rho2 z im_m φ n v.1)) ^ 3) :=
  H.Q_bounds_ii H.ent.cumExp

/-- For a model with truncated entries, the bilinear quadratic fluctuation
has scale `(1 + φ)⁴ (χ + √rho2)³` under the eventual bounds
`rho2 ≤ 1`, `(1 + φ)χ ≤ n^(-cχ)`, and `Im z ≥ 1/n`. -/
theorem Model.Q_bounds_ii (H : Model μ p B A Z z φ K) (E : Entries μ p Z χ C4 cχ)
    (hρ : ∀ᶠ n : ℕ in Filter.atTop, ∀ u,
      rho2 z (fun n u => (mdet (B n) (A n) (z n u)).im) φ n u ≤ 1)
    (hs : ∀ᶠ n : ℕ in Filter.atTop, ∀ u, (1 + φ n u) * χ n ≤ (n : ℝ) ^ (-cχ))
    (hη : ∀ᶠ n : ℕ in Filter.atTop, ∀ u, (n : ℝ)⁻¹ ≤ (z n u).im) :
    SDom μ (fun n (v : Vx U p n) ω => ‖Qxy B A Z z n v ω‖)
      (fun n v _ => (1 + φ n v.1) ^ 4 *
        (χ n + √(rho2 z (fun n u => (mdet (B n) (A n) (z n u)).im) φ n v.1)) ^ 3) :=
  AnisotropicLocalLaws.Q_bounds_ii (KL := 4 * K)
    { std := H.standing, ent := E, one_le_KL := by linarith [H.one_le], norm_L0 := H.norm_L0
      rho_le := hρ, small := hs, eta := hη }

end Final

end AnisotropicLocalLaws
