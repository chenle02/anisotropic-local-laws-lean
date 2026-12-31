import AnisotropicLocalLaws.Fluctuation.AlmostSureEntries
import AnisotropicLocalLaws.Fluctuation.NullSets
import AnisotropicLocalLaws.LocalLaw.BulkDomain

/-! # Local laws under almost sure entry bounds

`BddLawAS` states local-law bounds for all entries bounded almost surely.
`bddLawAS_iff` identifies this property with the pointwise-bound formulation.
The domain results cover exterior regions, regular-edge strips, and positive-height bulk regions.
`Model.stochastic_estimate_as` gives anisotropic and averaged fluctuation estimates.
-/

open MeasureTheory ProbabilityTheory Filter Metric Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators Topology

universe u v

namespace AnisotropicLocalLaws

/-! ### Local laws as a domain property -/

section Law
variable {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {g : ℕ → ℂ → ℝ} {N : ℕ} {S : ℕ → Set ℂ}

/-- Every independent centered entry family with the stated variance,
fourth-moment, and almost sure support bounds satisfies the three local-law
estimates on the domain, with the additional eventual support decay. -/
def BddLawAS (p : ℕ → ℕ) (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (A : ∀ n, Matrix (Fin n) (Fin n) ℝ) (g : ℕ → ℂ → ℝ) (N : ℕ) (S : ℕ → Set ℂ) : Prop :=
  ∀ (Ω : ℕ → Type u) [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)] (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ)
    (χ : ℕ → ℝ) (C4 c : ℝ), EntriesAS μ p Z χ C4 c →
    (∀ᶠ n : ℕ in atTop, χ n ≤ (n : ℝ) ^ (-c)) → DomLaw μ p B A Z χ g N S

/-- The local-law property for almost sure entry bounds is equivalent
to the property for pointwise entry bounds. -/
theorem bddLawAS_iff : BddLawAS.{u} p B A g N S ↔ BddLaw.{u} p B A g N S := by
  constructor
  · intro L Ω _ μ _ Z χ C4 c E hχ
    exact L Ω μ Z χ C4 c E.entriesAS hχ
  · intro L Ω _ μ _ Z χ C4 c E hχ
    exact (L Ω μ (clipZ χ Z) χ C4 c E.entries_clip hχ).congr_version
      (Eventually.of_forall fun n => (E.clip_ae_eq n).symm)

variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ} {χ : ℕ → ℝ}
  {C4 c : ℝ}

end Law

/-! ### Exterior, edge, and bulk domains -/

section Regions
variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χ : ℕ → ℝ} {τ₀ C4 cχ ε τ τA τ' ω : ℝ} {Atoms : ℕ → Set ℝ} {e he : ℕ → ℝ} {N : ℕ}
  {S : ℕ → Set ℂ}

/-- Under the model assumptions and `τ, τ′ ∈ (0, 1)`, the exterior domain
satisfies the local-law property with almost sure entry bounds and `g = 1`. -/
theorem ModelSeq.bddLawAS_ext (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hτ : 0 < τ) (hτ1 : τ < 1)
    (h' : 0 < τ') (h1' : τ' < 1) :
    BddLawAS.{v} p B A (fun _ _ => 1) 1 (ThetaExt p B A τ τA τ' Atoms) :=
  bddLawAS_iff.mpr (H.bddLaw_ext hτ hτ1 h' h1')

/-- A strip near the stated regular edges satisfies the local-law property
with almost sure entry bounds and square-root edge scale, under the stated
width, height, and regularity bounds. -/
theorem ModelSeq.bddLawAS_strip (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hε0 : 0 < ε) (hετ : ε ≤ τ)
    (hτ1 : τ < 1) (hτ' : τ' ≤ edgeTau τ₀ τ) (hN : 1 ≤ N)
    (hR : ∀ n, N ≤ n → (edgeStrip ε τ τA τ' Atoms e n).Nonempty →
      IsRegularEdge (B n) (A n) τ (e n) (he n)) :
    BddLawAS.{v} p B A (gEdge e) N (edgeStrip ε τ τA τ' Atoms e) :=
  bddLawAS_iff.mpr (H.bddLaw_strip hε0 hετ hτ1 hτ' hN hR)

/-- A vertical domain with deterministic `Im h ≥ ω > 0` satisfies the
local-law property with almost sure entry bounds and `g = 1`. -/
theorem ModelSeq.bddLawAS_imh (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (V : VertDom τ S) (hτ : 0 < τ)
    (hτ1 : τ < 1) (hN : 1 ≤ N) (hω0 : 0 < ω) (hω1 : ω ≤ 1)
    (hh : ∀ n, N ≤ n → ∀ w ∈ S n, ω ≤ (w - phi (A n) (mdet (B n) (A n) w)).im) :
    BddLawAS.{v} p B A (fun _ _ => 1) N S :=
  bddLawAS_iff.mpr (H.bddLaw_imh V hτ hτ1 hN hω0 hω1 hh)

end Regions







/-! ### Anisotropic and averaged fluctuation estimates -/

section Stoch
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {U : ℕ → Type*} {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {z : ∀ n, U n → ℂ} {φ : ∀ n, U n → ℝ} {K : ℝ} {χ : ℕ → ℝ} {C4 cχ : ℝ}

/-- For a model with almost surely bounded entries, bilinear fluctuations
are dominated by `PhiT` under the stated eventual bounds on `rho2`,
the support scale, and the spectral height. -/
theorem Model.aniso_Ups_as (H : Model μ p B A Z z φ K) (E : EntriesAS μ p Z χ C4 cχ)
    (hρ : ∀ᶠ n : ℕ in atTop, ∀ u,
      rho2 z (fun n u => (mdet (B n) (A n) (z n u)).im) φ n u ≤ 1)
    (hs : ∀ᶠ n : ℕ in atTop, ∀ u, (1 + φ n u) * χ n ≤ (n : ℝ) ^ (-cχ))
    (hη : ∀ᶠ n : ℕ in atTop, ∀ u, (n : ℝ)⁻¹ ≤ (z n u).im) :
    SDom μ (fun n (v : Ux U p n) ω => ‖UpsU B A z Z n v ω‖)
      (fun n v _ => PhiT z (fun n u => (mdet (B n) (A n) (z n u)).im) φ χ n v.1) := by
  have hZ : ∀ᶠ n : ℕ in atTop, clipZ χ Z n =ᵐ[μ n] Z n := Eventually.of_forall E.clip_ae_eq
  refine ((H.congr_version hZ).aniso_Ups E.entries_clip hρ hs hη).congr_ae_left ?_
  filter_upwards [hZ] with n hn v
  filter_upwards [hn] with ω e
  simp only [UpsU, e]

/-- For a model with almost surely bounded entries and the stated eventual
scale bounds, normalized tested traces of the fluctuation are dominated by `PhiT²`. -/
theorem Model.averaged_Ups_as (H : Model μ p B A Z z φ K) (E : EntriesAS μ p Z χ C4 cχ)
    (hρ : ∀ᶠ n : ℕ in atTop, ∀ u,
      rho2 z (fun n u => (mdet (B n) (A n) (z n u)).im) φ n u ≤ 1)
    (hs : ∀ᶠ n : ℕ in atTop, ∀ u, (1 + φ n u) * χ n ≤ (n : ℝ) ^ (-cχ))
    (hη : ∀ᶠ n : ℕ in atTop, ∀ u, (n : ℝ)⁻¹ ≤ (z n u).im) :
    SDom μ (fun n (w : Wx U p n) ω => ‖TupsT B A z Z n w ω‖)
      (fun n w _ => PhiT z (fun n u => (mdet (B n) (A n) (z n u)).im) φ χ n w.1 ^ 2) := by
  have hZ : ∀ᶠ n : ℕ in atTop, clipZ χ Z n =ᵐ[μ n] Z n := Eventually.of_forall E.clip_ae_eq
  refine ((H.congr_version hZ).averaged_Ups E.entries_clip hρ hs hη).congr_ae_left ?_
  filter_upwards [hZ] with n hn w
  filter_upwards [hn] with ω e
  simp only [TupsT, e]

/-- For a model with almost surely bounded entries and the stated eventual
scale bounds, the fluctuation has weak operator scale `PhiT` and
normalized tested traces have scale `PhiT²`. -/
theorem Model.stochastic_estimate_as (H : Model μ p B A Z z φ K) (E : EntriesAS μ p Z χ C4 cχ)
    (hρ : ∀ᶠ n : ℕ in atTop, ∀ u,
      rho2 z (fun n u => (mdet (B n) (A n) (z n u)).im) φ n u ≤ 1)
    (hs : ∀ᶠ n : ℕ in atTop, ∀ u, (1 + φ n u) * χ n ≤ (n : ℝ) ^ (-cχ))
    (hη : ∀ᶠ n : ℕ in atTop, ∀ u, (n : ℝ)⁻¹ ≤ (z n u).im) :
    ODomMat μ (fun n u ω => Ups (B n) (A n) (z n u) (Z n ω))
        (fun n u _ => PhiT z (fun n u => (mdet (B n) (A n) (z n u)).im) φ χ n u) ∧
      SDom μ (fun n (w : Wx U p n) ω => ‖TupsT B A z Z n w ω‖)
        (fun n w _ => PhiT z (fun n u => (mdet (B n) (A n) (z n u)).im) φ χ n w.1 ^ 2) :=
  ⟨odom_of_ball (K := fun n u ω => Ups (B n) (A n) (z n u) (Z n ω))
      (ζ := fun n u => PhiT z (fun n u => (mdet (B n) (A n) (z n u)).im) φ χ n u)
      (H.aniso_Ups_as E hρ hs hη),
    H.averaged_Ups_as E hρ hs hη⟩

end Stoch

end AnisotropicLocalLaws
