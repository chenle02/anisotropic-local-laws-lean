import AnisotropicLocalLaws.Comparison.GreenFunction
import AnisotropicLocalLaws.LocalLaw.FullSpectrumFromComparison

/-! # Local laws on the full spectral domain

`comparisonLemma` gives Green function comparison on every admissible domain.
`local_law_full_spectrum` combines anisotropic scale χ + Ψ and averaged scale 1/(nη)
under eventual edge and bulk regularity with a common bulk regularity function.
-/

open MeasureTheory Filter Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u v

namespace AnisotropicLocalLaws

/-- Green function comparison holds on every admissible domain. -/
theorem comparisonLemma : ComparisonLemma.{u} :=
  fun _ _ _ _ _ _ _ M hη L => greenComparison M hη L

variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χ : ℕ → ℝ} {τ₀ C4 cχ τ τA : ℝ} {atoms : ℕ → Finset ℝ}

/-- Under the standing assumptions and eventual regularity of all edges and bulk
components, the full domain has anisotropic scale χ + Ψ and averaged scale `1/(nη)`.
The bulk regularity function is common to every size and component. -/
theorem local_law_full_spectrum {ι : ℕ → Type*} {l u : ∀ n, ι n → ℝ} {c : ℝ → ℝ} {N : ℕ}
    (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hτ : 0 < τ) (hτ1 : τ < 1) (hτA : 0 < τA) (hN : 1 ≤ N)
    (hM : ∀ n, N ≤ n → RegularModel (B n) (A n) τ₀ τ (atoms n) (l n) (u n))
    (hb : ∀ n, N ≤ n → ∀ k, RegBulk (B n) (A n) (l n k) (u n k) τ c) :
    ODomMat μ (fun n (w : DomLab N (ThetaAll τ τA fun n => (atoms n : Set ℝ)) n) ω =>
        Jmat (B n) (A n) w.1 (Z n ω) - Pimat (B n) (A n) w.1 (mdet (B n) (A n) w.1))
      (fun n w _ => χ n + PsiT (fun n (w : DomLab N (ThetaAll τ τA fun n => (atoms n : Set ℝ)) n) =>
        w.1) (fun n w => (mdet (B n) (A n) w.1).im) n w) ∧
    SDom μ (fun n (w : DomLab N (ThetaAll τ τA fun n => (atoms n : Set ℝ)) n) ω =>
        ‖mn (B n) (A n) w.1 (Z n ω) - mdet (B n) (A n) w.1‖)
      (fun n w _ => ((n : ℝ) * w.1.im)⁻¹) :=
  ⟨full_spectrum_aniso H hτ hτ1 hτA hN hM hb,
    full_spectrum_of_lemma comparisonLemma H hτ hτ1 hτA hN hM hb⟩

end AnisotropicLocalLaws
