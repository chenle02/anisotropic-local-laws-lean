import AnisotropicLocalLaws.Dyson.SupportConsistency
import AnisotropicLocalLaws.Eigenvalues.EventualEdge
import AnisotropicLocalLaws.LinearStatistics.EventualRate
import AnisotropicLocalLaws.LocalLaw.OutsideSpectrumEventual

/-! # Consequences of eventual spectral regularity

`ModelSeq.eventual_suppInput` supplies deterministic support data at each positive size.
`eventual_rigidity_ii` places all eigenvalues near the deterministic support with high probability.
`eventual_outside_spectrum` gives an anisotropic law away from that support.
`eventual_lss_rate` bounds linear statistics uniformly over a smooth test-function class.
-/

open MeasureTheory Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

section Seq
variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χ : ℕ → ℝ} {τ₀ C4 cχ τ τA δ K : ℝ} {c : ℝ → ℝ} {N : ℕ}

omit [∀ n, IsProbabilityMeasure (μ n)] in
/-- The facts on `supp F` hold for every model of the sequence with `n ≥ 1`. -/
theorem ModelSeq.eventual_suppInput (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) {n : ℕ} (hn : 1 ≤ n) :
    SuppInput (H.symm_A n) (B n) (detAtoms (B n) (A n)) (detL (B n) (A n)) (detR (B n) (A n)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpp : 0 < p n := by exact_mod_cast (mul_pos H.tau_pos hn').trans_le (H.aspect_low n)
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Fin (p n)) := ⟨⟨0, hpp⟩⟩
  exact suppInput_detLaw (H.symm_B n) (H.symm_A n)

/-- If every edge is regular at all sufficiently large sizes, then for every ε > 0
all eigenvalues are within n⁻²ᐟ³⁺ᵋ of the deterministic support with high probability. -/
theorem eventual_rigidity_ii (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hτ : 0 < τ) (hN : 1 ≤ N)
    (hR : ∀ n, N ≤ n → ∀ e : Bool × Fin (detN (B n) (A n)),
      ∃ he, IsRegularEdge (B n) (A n) τ (endPt (detL (B n) (A n)) (detR (B n) (A n)) e) he) :
    ∀ ε : ℝ, 0 < ε → WHP μ fun n => {ω | ∀ x ∈ spectrum ℝ ((Z n ω)ᵀ * A n * Z n ω + B n),
      Metric.infDist x (detLaw (B n) (A n)).support < (n : ℝ) ^ (-(2 / 3 : ℝ) + ε)} :=
  eventual_near_support H hτ hN (fun _ hn => H.eventual_suppInput (hN.trans hn)) hR

/-- Eventual edge regularity gives an anisotropic local law with scale
`χ + √(Im m/(nη))` on the domain separated from the support and the atoms. -/
theorem eventual_outside_spectrum (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hτ : 0 < τ) (hτA : 0 < τA)
    (hN : 1 ≤ N)
    (hR : ∀ n, N ≤ n → ∀ e : Bool × Fin (detN (B n) (A n)),
      ∃ he, IsRegularEdge (B n) (A n) τ (endPt (detL (B n) (A n)) (detR (B n) (A n)) e) he) :
    ODomMat μ (fun n (z : DomLab 1 (ThetaRig p B A (fun n => detAtoms (B n) (A n)) τ τA) n) ω =>
        Jmat (B n) (A n) z.1 (Z n ω) - Pimat (B n) (A n) z.1 (mdet (B n) (A n) z.1))
      (fun n z _ => χ n + √((mdet (B n) (A n) z.1).im / (n * z.1.im))) :=
  eventual_local_law_near_support H hτ hτA hN (fun _ hn => H.eventual_suppInput (hN.trans hn)) hR

/-- Under eventual edge and bulk regularity, one high probability event contains
all eigenvalues in the δ-neighborhood of the support and bounds, for every test function
in the stated class, the centered sum by nᵋ and the empirical integral error by nᵋ/n. -/
theorem eventual_lss_rate (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hτ : 0 < τ) (hN : 1 ≤ N)
    (hR : ∀ n, N ≤ n → ∀ e : Bool × Fin (detN (B n) (A n)),
      ∃ he, IsRegularEdge (B n) (A n) τ (endPt (detL (B n) (A n)) (detR (B n) (A n)) e) he)
    (hb : ∀ n, N ≤ n → ∀ k,
      RegBulk (B n) (A n) (detL (B n) (A n) k) (detR (B n) (A n) k) τ c)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∀ ε : ℝ, 0 < ε → WHP μ fun n => {ω |
      (∀ j, lssEig (B n + (Z n ω)ᵀ * A n * Z n ω) j ∈
        Metric.thickening δ (detLaw (B n) (A n)).support) ∧
      ∀ f : ℝ → ℝ, LssClass (detLaw (B n) (A n)).support δ K f →
        |∑ j, f (lssEig (B n + (Z n ω)ᵀ * A n * Z n ω) j) -
          p n * ∫ x, f x ∂(detLaw (B n) (A n))| ≤ (n : ℝ) ^ ε ∧
        |∫ x, f x ∂(EmpiricalMeasure.empiricalMeasure
            (lssEig (B n + (Z n ω)ᵀ * A n * Z n ω))) -
          ∫ x, f x ∂(detLaw (B n) (A n))| ≤ (n : ℝ) ^ ε / n} :=
  eventual_linear_statistics_rate H hτ hN (fun _ hn => H.eventual_suppInput (hN.trans hn)) hR hb hδ hδ1

end Seq

end AnisotropicLocalLaws
