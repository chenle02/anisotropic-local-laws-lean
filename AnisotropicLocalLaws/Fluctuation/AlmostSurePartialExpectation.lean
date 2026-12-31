import AnisotropicLocalLaws.Fluctuation.PartialExpectationBound
import AnisotropicLocalLaws.Fluctuation.AlmostSureEntries
import AnisotropicLocalLaws.Fluctuation.NullSets
import AnisotropicLocalLaws.Probability.CumulantBounds

/-! # Partial expectations under almost sure entry bounds

The expectation identities for `XJ` and `Υ`, and the bound for the off-diagonal covariance term,
hold for matrices whose entries are bounded only almost surely.
-/

open MeasureTheory Filter Finset
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u v

namespace AnisotropicLocalLaws

section One
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : Matrix p p ℝ} {A : Matrix n n ℝ} {z : ℂ}
  {Z Z' : Ω → Matrix n p ℝ}

/-- The second-cumulant remainder agrees for almost surely equal matrices. -/
theorem remTwo_version (h : Z' =ᵐ[P] Z) (m : n) (i : p) (a b : Idx p n) :
    remTwo P B A z Z' m i a b = remTwo P B A z Z m i a b := by
  unfold remTwo
  rw [cumulant_congr (h.mono fun ω e => congrArg (fun M => M m i) e) 2,
    integral_version h (fun M => (M m i : ℂ) * Jmat B A z M a b),
    integral_version h (fun M =>
      deriv (fun t : ℝ => Jmat B A z (replaceRealEntry M m i t) a b) (M m i))]

end One

section ModelSection
variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ} {A : ∀ n, Matrix (Fin n) (Fin n) ℝ}
  {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ} {χ : ℕ → ℝ} {τ₀ C4 cχ : ℝ}
  {Ω' : ℕ → Type v} [∀ n, MeasurableSpace (Ω' n)] {μ' : ∀ n, Measure (Ω' n)}
  [∀ n, IsProbabilityMeasure (μ' n)]
  {Zt : ∀ n, Ω' n → Matrix (Fin n) (Fin (p n)) ℝ} {χt : ℕ → ℝ} {C4t ct : ℝ}

/-- The two forms of the second-block expectation of `XJ`, for almost surely bounded entries. -/
theorem gamma_o_XJ_as (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (E : EntriesAS μ' p Zt χt C4t ct)
    (n : ℕ) {z : ℂ} (hz : 0 < z.im) (m : Fin n) (b : Ix p n) :
    (∫ ω, (Xmat (Zt n ω) * Jmat (B n) (A n) z (Zt n ω)) (lab2 m) b ∂(μ' n) =
      -(ninv (Fin n) * ∑ i : Fin (p n), ∫ ω, Jmat (B n) (A n) z (Zt n ω) (lab1 i) (lab1 i) *
          Jmat (B n) (A n) z (Zt n ω) (lab2 m) b ∂(μ' n)) -
        ninv (Fin n) * ∑ i : Fin (p n), ∫ ω, Jmat (B n) (A n) z (Zt n ω) (lab1 i) (lab2 m) *
          Jmat (B n) (A n) z (Zt n ω) (lab1 i) b ∂(μ' n) +
        remRow2 (μ' n) (B n) (A n) z (Zt n) m b) ∧
    ∫ ω, (Xmat (Zt n ω) * Jmat (B n) (A n) z (Zt n ω)) (lab2 m) b ∂(μ' n) =
      -(∫ ω, (Gamd (Jmat (B n) (A n) z (Zt n ω)) * Jmat (B n) (A n) z (Zt n ω)) (lab2 m) b
          ∂(μ' n)) -
        (∫ ω, (Gamo (Jmat (B n) (A n) z (Zt n ω)) * Jmat (B n) (A n) z (Zt n ω)) (lab2 m) b
          ∂(μ' n)) +
        remRow2 (μ' n) (B n) (A n) z (Zt n) m b := by
  have h := gamma_o_XJ H E.entries_clip n hz m b
  have hZ := E.clip_ae_eq n
  have e1 := integral_version hZ fun M => (Xmat M * Jmat (B n) (A n) z M) (lab2 m) b
  have e2 := fun i : Fin (p n) => integral_version hZ fun M =>
    Jmat (B n) (A n) z M (lab1 i) (lab1 i) * Jmat (B n) (A n) z M (lab2 m) b
  have e3 := fun i : Fin (p n) => integral_version hZ fun M =>
    Jmat (B n) (A n) z M (lab1 i) (lab2 m) * Jmat (B n) (A n) z M (lab1 i) b
  have e4 := integral_version hZ fun M =>
    (Gamd (Jmat (B n) (A n) z M) * Jmat (B n) (A n) z M) (lab2 m) b
  have e5 := integral_version hZ fun M =>
    (Gamo (Jmat (B n) (A n) z M) * Jmat (B n) (A n) z M) (lab2 m) b
  simpa only [remRow2, remTwo_version hZ, e1, e2, e3, e4, e5] using h

/-- The expected second-block fluctuation is the negative off-diagonal correction plus the row
remainder, for almost surely bounded entries. The correction is `n⁻¹ J P₁ J` at every outcome. -/
theorem gamma_o_Ups_two_as (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (E : EntriesAS μ' p Zt χt C4t ct)
    (n : ℕ) {z : ℂ} (hz : 0 < z.im) (m : Fin n) (b : Ix p n) :
    (∫ ω, Ups (B n) (A n) z (Zt n ω) (lab2 m) b ∂(μ' n) =
      -(∫ ω, (Gamo (Jmat (B n) (A n) z (Zt n ω)) * Jmat (B n) (A n) z (Zt n ω)) (lab2 m) b
          ∂(μ' n)) +
        remRow2 (μ' n) (B n) (A n) z (Zt n) m b) ∧
    ∀ ω, (Gamo (Jmat (B n) (A n) z (Zt n ω)) * Jmat (B n) (A n) z (Zt n ω)) (lab2 m) b =
      ninv (Fin n) *
        (Jmat (B n) (A n) z (Zt n ω) * P1 * Jmat (B n) (A n) z (Zt n ω) :
          Matrix (Ix p n) (Ix p n) ℂ) (lab2 m) b := by
  refine ⟨?_, fun ω => Gamo_J_row2 (H.symm_B n) (H.symm_A n) hz (Zt n ω) m b⟩
  have h := (gamma_o_Ups_two H E.entries_clip n hz m b).1
  have hZ := E.clip_ae_eq n
  have e1 := integral_version hZ fun M => Ups (B n) (A n) z M (lab2 m) b
  have e2 := integral_version hZ fun M =>
    (Gamo (Jmat (B n) (A n) z M) * Jmat (B n) (A n) z M) (lab2 m) b
  simpa only [remRow2, remTwo_version hZ, e1, e2] using h

/-- The expected first-block fluctuation is `-n⁻¹ E(J P₂ J)` plus the row remainder, for almost
surely bounded entries. -/
theorem gamma_o_Ups_one_as (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (E : EntriesAS μ' p Zt χt C4t ct)
    (n : ℕ) {z : ℂ} (hz : 0 < z.im) (i : Fin (p n)) (b : Ix p n) :
    ∫ ω, Ups (B n) (A n) z (Zt n ω) (lab1 i) b ∂(μ' n) =
      -(ninv (Fin n) * ∫ ω, (Jmat (B n) (A n) z (Zt n ω) * P2 *
          Jmat (B n) (A n) z (Zt n ω) : Matrix (Ix p n) (Ix p n) ℂ) (lab1 i) b ∂(μ' n)) +
        remRow1 (μ' n) (B n) (A n) z (Zt n) i b := by
  have h := gamma_o_Ups_one H E.entries_clip n hz i b
  have hZ := E.clip_ae_eq n
  have e1 := integral_version hZ fun M => Ups (B n) (A n) z M (lab1 i) b
  have e2 := integral_version hZ fun M =>
    (Jmat (B n) (A n) z M * P2 * Jmat (B n) (A n) z M : Matrix (Ix p n) (Ix p n) ℂ) (lab1 i) b
  simpa only [remRow1, remTwo_version hZ, e1, e2] using h

variable {τ : ℝ} {N : ℕ} {S : ℕ → Set ℂ} {g : ℕ → ℂ → ℝ} {U : ℕ → Type*}

/-- For almost surely bounded entries and a comparison `J - Π = O_≺(φ)` with any nonnegative `φ`,
the entries of `Gamo J * J` with a second-block row are stochastically dominated by `rho2`. -/
theorem gamma_o_bound_as (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hS : SubDom p B A τ₀ τ N S g)
    (E : EntriesAS μ' p Zt χt C4t ct) (hχ : ∀ᶠ n : ℕ in atTop, χt n ≤ (n : ℝ) ^ (-ct))
    (z : ∀ n, U n → ℂ) (hz : ∀ n (u : U n), N ≤ n ∧ z n u ∈ S n)
    (φ : ∀ n, U n → ℝ) (hφ0 : ∀ n u, 0 ≤ φ n u)
    (hJ : ODomMat μ' (fun n u ω => Jmat (B n) (A n) (z n u) (Zt n ω) -
      Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u))) (fun n u _ => φ n u)) :
    SDom μ' (U := fun n => U n × (Fin n × Ix p n))
      (fun n v ω => ‖(Gamo (Jmat (B n) (A n) (z n v.1) (Zt n ω)) *
        Jmat (B n) (A n) (z n v.1) (Zt n ω)) (lab2 v.2.1) v.2.2‖)
      (fun n v _ => rho2 z (fun n u => (mdet (B n) (A n) (z n u)).im) φ n v.1) := by
  have hJ' : ODomMat μ' (fun n u ω => Jmat (B n) (A n) (z n u) (clipZ χt Zt n ω) -
      Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u))) (fun n u _ => φ n u) := by
    refine hJ.congr_ae_left (Eventually.of_forall fun n u => ?_)
    filter_upwards [E.clip_ae_eq n] with ω hω
    simp only [hω]
  refine (gamma_o_bound H hS E.entries_clip hχ z hz φ hφ0 hJ').congr_ae_left
    (Eventually.of_forall fun n v => ?_)
  filter_upwards [E.clip_ae_eq n] with ω hω
  simp only [hω]

end ModelSection

end AnisotropicLocalLaws
