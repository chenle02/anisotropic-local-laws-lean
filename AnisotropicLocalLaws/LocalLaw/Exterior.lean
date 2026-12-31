import AnisotropicLocalLaws.LocalLaw.ExteriorAnisotropic
import AnisotropicLocalLaws.Truncation.AveragedTransfer

/-! # Averaged and anisotropic laws on the exterior domain

`local_law_exterior_average` bounds the averaged error by 1/(nη) under
Green function comparison and the standing assumptions.
`local_law_exterior_subdomain` combines this with the anisotropic local law
of scale χ + Ψ on the same exterior domain.
-/

open MeasureTheory Filter Finset ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χ : ℕ → ℝ} {τ₀ C4 cχ τ τA τ' : ℝ} {Atoms : ℕ → Set ℝ}

/-- The standing assumptions and exterior Green function comparison give averaged
error dominated by `1/(nη)` on the exterior domain. -/
theorem local_law_exterior_average (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hτ : 0 < τ) (hτ1 : τ < 1)
    (h' : 0 < τ') (h1' : τ' < 1)
    (G : GreenComparison.{u} p B A 1 (ThetaExt p B A τ τA τ' Atoms)) :
    SDom μ (fun n (u : DomLab 1 (ThetaExt p B A τ τA τ' Atoms) n) ω =>
        ‖mn (B n) (A n) u.1 (Z n ω) - mdet (B n) (A n) u.1‖)
      (fun n u _ => ((n : ℝ) * u.1.im)⁻¹) := by
  have hH := imhH_pos hτ H.tau_pos
  have h0 := H.tau_pos
  refine chi_free_transfer (g := fun _ _ => 1) (τ := τ) (cm := τ₀ / (τ₀⁻¹ + imhH τ τ₀) ^ 2)
    (H.ext_modelDet hτ hτ1 h' h1') H.c1 H.c4 H.C4_pos.le hτ (ThetaExt.eta_ge hτ)
    (fun n u => u.2.2.1.2.2.2.1) (fun n u => ?_) (by positivity)
    (fun n u => (H.ext_im hτ h' u.2.1 u.2.2).1) (H.bddLaw_ext hτ hτ1 h' h1') G
  calc τ * u.1.im ≤ τ * τ⁻¹ := mul_le_mul_of_nonneg_left u.2.2.1.2.2.2.1 hτ.le
    _ = 1 := mul_inv_cancel₀ hτ.ne'

/-- On the exterior domain, the standing assumptions and Green function comparison
give anisotropic scale χ + Ψ and averaged scale `1/(nη)`. -/
theorem local_law_exterior_subdomain (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hτ : 0 < τ)
    (hτ1 : τ < 1) (h' : 0 < τ') (h1' : τ' < 1)
    (G : GreenComparison.{u} p B A 1 (ThetaExt p B A τ τA τ' Atoms)) :
    ODomMat μ (fun n (u : DomLab 1 (ThetaExt p B A τ τA τ' Atoms) n) ω =>
        Jmat (B n) (A n) u.1 (Z n ω) - Pimat (B n) (A n) u.1 (mdet (B n) (A n) u.1))
      (fun n u _ => χ n + PsiT (fun n (u : DomLab 1 (ThetaExt p B A τ τA τ' Atoms) n) => u.1)
        (fun n u => (mdet (B n) (A n) u.1).im) n u) ∧
    SDom μ (fun n (u : DomLab 1 (ThetaExt p B A τ τA τ' Atoms) n) ω =>
        ‖mn (B n) (A n) u.1 (Z n ω) - mdet (B n) (A n) u.1‖)
      (fun n u _ => ((n : ℝ) * u.1.im)⁻¹) :=
  ⟨(local_law_exterior H hτ hτ1 h' h1').2, local_law_exterior_average H hτ hτ1 h' h1' G⟩

end AnisotropicLocalLaws
