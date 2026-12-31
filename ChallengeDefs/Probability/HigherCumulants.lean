import Mathlib
import ChallengeDefs.Probability.PowerCounting
import ChallengeDefs.Probability.StochasticDomination

/-! Definitions copied from `AnisotropicLocalLaws.Probability.HigherCumulants` by `scripts/comparator/generate.py`. -/

open MeasureTheory ProbabilityTheory Filter Finset

open scoped BigOperators

namespace AnisotropicLocalLaws

section CumulantBounds

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The truncation assumption for one entry: centred, variance `1/n`, fourth moment at most
`C₄/n²`, bounded by `χ`. -/
structure EntryLaw (μ : Measure Ω) (ξ : Ω → ℝ) (n : ℕ) (χ C4 : ℝ) : Prop where
  meas : AEStronglyMeasurable ξ μ
  bdd : ∀ ω, |ξ ω| ≤ χ
  mean : ∫ ω, ξ ω ∂μ = 0
  var : ∫ ω, ξ ω ^ 2 ∂μ = (n : ℝ)⁻¹
  fourth : ∫ ω, ξ ω ^ 4 ∂μ ≤ C4 / (n : ℝ) ^ 2

/-- The constant `C_k`; it depends on `k` and `C₄` only. -/
noncomputable def Ccum (C4 : ℝ) (k : ℕ) : ℝ := PowerCounting.cumConst (1 + C4) k

end CumulantBounds

section Higher

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {U : ℕ → Type*}

/-- `(E Y^{2e})^{1/(2e)}` for a nonnegative `Y`. -/
noncomputable def momR {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Y : Ω → ℝ) (e : ℕ) : ℝ :=
  (∫ ω, Y ω ^ (2 * e) ∂μ) ^ (((2 * e : ℕ) : ℝ)⁻¹)

/-- The factors other than `a` that are differentiated. -/
def act {e : ℕ} (κ : Fin (2 * e) → ℕ) : Finset (Fin (2 * e)) :=
  univ.filter fun i => (i : ℕ) ≠ 0 ∧ κ i ≠ 0

/-- The order `r` of the derivative of `a`. -/
def ordA {e : ℕ} (he : 1 ≤ e) (κ : Fin (2 * e) → ℕ) : ℕ := κ ⟨0, by omega⟩

/-- The weighted site sum of `dA` at the first-factor order times the
product of `dY` over the other factors with positive derivative orders. -/
noncomputable def calW {St : Type*} [Fintype St] {e : ℕ} (he : 1 ≤ e) (c : ℝ)
    (dA dY : St → ℕ → ℝ) (κ : Fin (2 * e) → ℕ) : ℝ :=
  c * ∑ s, dA s (ordA he κ) * ∏ i ∈ act κ, dY s (κ i)

/-- Nonnegative measurable site data, a weight in `[0, 1]`, a polynomial
site-count bound, and a polynomial bound on the common undifferentiated factor. -/
structure SiteData {St : ℕ → Type*} [∀ n, Fintype (St n)]
    (μ : ∀ n, Measure (Ω n)) (c : ∀ n, U n → ℝ) (dA dY : ∀ n, U n → St n → ℕ → Ω n → ℝ)
    (Yabs : ∀ n, U n → Ω n → ℝ) (C : ℝ) : Prop where
  C_nonneg : 0 ≤ C
  c_nonneg : ∀ n u, 0 ≤ c n u
  c_le : ∀ n u, c n u ≤ 1
  card : ∀ᶠ n : ℕ in atTop, (Fintype.card (St n) : ℝ) ≤ (n : ℝ) ^ C
  dA_nonneg : ∀ n u s r ω, 0 ≤ dA n u s r ω
  dY_nonneg : ∀ n u s l ω, 0 ≤ dY n u s l ω
  dA_meas : ∀ n u s r, AEStronglyMeasurable (dA n u s r) (μ n)
  dY_meas : ∀ n u s l, AEStronglyMeasurable (dY n u s l) (μ n)
  Y_meas : ∀ n u, AEStronglyMeasurable (Yabs n u) (μ n)
  Y_nonneg : ∀ n u ω, 0 ≤ Yabs n u ω
  dY_zero : ∀ n u s ω, dY n u s 0 ω = Yabs n u ω
  Y_le : ∀ᶠ n : ℕ in atTop, ∀ u ω, Yabs n u ω ≤ (n : ℝ) ^ C

variable {St : ℕ → Type*} [∀ n, Fintype (St n)] {c : ∀ n, U n → ℝ}
  {dA dY : ∀ n, U n → St n → ℕ → Ω n → ℝ} {Yabs : ∀ n, U n → Ω n → ℝ} {C : ℝ}

/-- `𝒲` as a random family. -/
noncomputable def famW {e : ℕ} (he : 1 ≤ e) (c : ∀ n, U n → ℝ)
    (dA dY : ∀ n, U n → St n → ℕ → Ω n → ℝ) (κ : Fin (2 * e) → ℕ) (n : ℕ) (u : U n) (ω : Ω n) : ℝ :=
  calW he (c n u) (fun s r => dA n u s r ω) (fun s l => dY n u s l ω) κ

/-- Stochastic bounds on site sums, individual derivative factors, and
three mixed sums used for the extremal derivative allocations. -/
structure SiteBounds (μ : ∀ n, Measure (Ω n)) (dA dY : ∀ n, U n → St n → ℕ → Ω n → ℝ)
    (φ α β γ₀ γ₁ γ₂ : ∀ n, U n → ℝ) : Prop where
  φ_nonneg : ∀ n u, 0 ≤ φ n u
  α_nonneg : ∀ n u, 0 ≤ α n u
  β_nonneg : ∀ n u, 0 ≤ β n u
  sumA : ∀ r, SDom μ (fun n u ω => ∑ s, dA n u s r ω) (fun n u _ => (1 + φ n u) ^ r * α n u)
  supY : ∀ l, 1 ≤ l → SDom μ (U := fun n => U n × St n) (fun n u ω => dY n u.1 u.2 l ω)
    (fun n u _ => (1 + φ n u.1) ^ (l - 1) * β n u.1)
  g0 : SDom μ (fun n u ω => ∑ s, dA n u s 0 ω * dY n u s 1 ω) (fun n u _ => γ₀ n u)
  g1 : SDom μ (fun n u ω => ∑ s, dA n u s 1 ω * dY n u s 1 ω) (fun n u _ => γ₁ n u)
  g2 : SDom μ (fun n u ω => ∑ s, dA n u s 0 ω * dY n u s 2 ω) (fun n u _ => γ₂ n u)

variable {φ α β γ₀ γ₁ γ₂ : ∀ n, U n → ℝ}

end Higher

end AnisotropicLocalLaws
