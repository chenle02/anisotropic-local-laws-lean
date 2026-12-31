import AnisotropicLocalLaws.Comparison.OnePoint
import AnisotropicLocalLaws.Fluctuation.AlmostSureLaws

/-! # Comparison with almost sure entry bounds

`GreenComparisonTest` states uniform moment comparison with almost sure support bounds.
`greenComparison_testFunction` deduces it from uniform comparison, including moment order zero.
-/

open MeasureTheory Filter Finset
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

/-- Uniform comparison of averaged resolvent moments for ensembles with almost sure
entry bounds, four matching moments, and anisotropic and averaged reference bounds. -/
def GreenComparisonTest (p : ℕ → ℕ) (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (A : ∀ n, Matrix (Fin n) (Fin n) ℝ) (N : ℕ) (S : ℕ → Set ℂ) : Prop :=
  ∀ (Ω : ℕ → Type u) [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)] (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ)
    (Ω' : ℕ → Type) [∀ n, MeasurableSpace (Ω' n)] (μ' : ∀ n, Measure (Ω' n))
    [∀ n, IsProbabilityMeasure (μ' n)] (Zm : ∀ n, Ω' n → Matrix (Fin n) (Fin (p n)) ℝ)
    (χ : ℕ → ℝ) (C4 c Cm c' : ℝ),
    SuppEvAS μ p Z χ C4 c →
    SuppEvAS μ' p Zm (fun n => Cm * (n : ℝ) ^ (-(1 / 2 : ℝ))) C4 c' →
    (∀ᶠ n : ℕ in atTop, ∀ a b, ∀ k ∈ Finset.Icc 1 4,
      ∫ ω, Zm n ω a b ^ k ∂(μ' n) = ∫ ω, Z n ω a b ^ k ∂(μ n)) →
    ∀ J K : ∀ n, DomLab N S n → ℝ, (∀ n u, 0 ≤ J n u) → (∀ n u, 0 ≤ K n u) →
    DDom (fun n u => J n u + K n u) (fun _ _ => 1) →
    ODomMat μ' (fun n (u : DomLab N S n) ω => Jmat (B n) (A n) u.1 (Zm n ω) -
      Pimat (B n) (A n) u.1 (mdet (B n) (A n) u.1)) (fun n u _ => J n u) →
    SDom μ' (fun n (u : DomLab N S n) ω => ‖mn (B n) (A n) u.1 (Zm n ω) - mdet (B n) (A n) u.1‖)
      (fun n u _ => K n u) →
    ∀ k : ℕ,
      DDom (fun n (u : DomLab N S n) =>
          ∫ ω, ‖mn (B n) (A n) u.1 (Z n ω) - mdet (B n) (A n) u.1‖ ^ (2 * k) ∂(μ n))
        (fun n u =>
          ∫ ω, ‖mn (B n) (A n) u.1 (Zm n ω) - mdet (B n) (A n) u.1‖ ^ (2 * k) ∂(μ' n) +
            (rho2 (fun n (u : DomLab N S n) => u.1) (fun n u => (mdet (B n) (A n) u.1).im) J n u +
              J n u ^ 2 + K n u) ^ (2 * k))

variable {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {N : ℕ} {S : ℕ → Set ℂ}

/-- Uniform comparison implies the formulation with almost sure support bounds for
every natural moment order. -/
theorem greenComparison_testFunction (G : GreenComparison.{u} p B A N S) :
    GreenComparisonTest.{u} p B A N S := by
  intro Ω _ μ _ Z Ω' _ μ' _ Zm χ C4 c Cm c' E Em hmom J K hJ hK hJK hJm hKm k
  by_cases hk : 1 ≤ k
  · have hmom' : ∀ᶠ n : ℕ in atTop, ∀ a b, ∀ j ∈ Finset.Icc 1 4,
        ∫ ω, asZ μ' (fun n => Cm * (n : ℝ) ^ (-(1 / 2 : ℝ))) Zm n ω a b ^ j ∂μ' n =
          ∫ ω, asZ μ χ Z n ω a b ^ j ∂μ n := by
      filter_upwards [hmom] with n hn a b j hj
      exact (integral_version (asZ_ae_eq μ' _ Zm n) (fun M => M a b ^ j)).trans
        ((hn a b j hj).trans (integral_version (asZ_ae_eq μ χ Z n) (fun M => M a b ^ j)).symm)
    have han : ODomMat μ' (fun n (u : DomLab N S n) ω =>
        Jmat (B n) (A n) u.1
          (asZ μ' (fun n => Cm * (n : ℝ) ^ (-(1 / 2 : ℝ))) Zm n ω) -
        Pimat (B n) (A n) u.1 (mdet (B n) (A n) u.1)) (fun n u _ => J n u) :=
      hJm.congr_ae_left (Eventually.of_forall fun n u => by
      filter_upwards [asZ_ae_eq μ' (fun n => Cm * (n : ℝ) ^ (-(1 / 2 : ℝ))) Zm n] with ω hω
      simp only [hω])
    have hav : SDom μ' (fun n (u : DomLab N S n) ω =>
        ‖mn (B n) (A n) u.1
          (asZ μ' (fun n => Cm * (n : ℝ) ^ (-(1 / 2 : ℝ))) Zm n ω) -
        mdet (B n) (A n) u.1‖) (fun n u _ => K n u) :=
      hKm.congr_ae_left (Eventually.of_forall fun n u => by
      filter_upwards [asZ_ae_eq μ' (fun n => Cm * (n : ℝ) ^ (-(1 / 2 : ℝ))) Zm n] with ω hω
      simp only [hω])
    have h := G Ω μ (asZ μ χ Z) Ω' μ'
      (asZ μ' (fun n => Cm * (n : ℝ) ^ (-(1 / 2 : ℝ))) Zm)
      χ C4 c Cm c' E.suppEv Em.suppEv hmom' J K hJ hK hJK han hav k hk
    intro ε hε
    filter_upwards [h ε hε] with n hn w
    have e1 := integral_version (asZ_ae_eq μ χ Z n)
      (fun M => ‖mn (B n) (A n) w.1 M - mdet (B n) (A n) w.1‖ ^ (2 * k))
    have e2 := integral_version
      (asZ_ae_eq μ' (fun n => Cm * (n : ℝ) ^ (-(1 / 2 : ℝ))) Zm n)
      (fun M => ‖mn (B n) (A n) w.1 M - mdet (B n) (A n) w.1‖ ^ (2 * k))
    simpa only [e1, e2] using hn w
  · have hk0 : k = 0 := by omega
    subst k
    intro ε hε
    filter_upwards [eventually_one_le_natCast] with n hn w
    simp only [Nat.mul_zero, pow_zero, integral_const, probReal_univ, one_smul]
    nlinarith [Real.one_le_rpow hn hε.le]

end AnisotropicLocalLaws
