import Mathlib
import ChallengeDefs.SampleNorm.Interpolation
import ChallengeDefs.Stability.Segments
import ChallengeDefs.Truncation.Transfer

/-! Definitions copied from `AnisotropicLocalLaws.Fluctuation.AlmostSureEntries` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Finset ProbabilityTheory

open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

/-- The clipping formula `max (-c) (min c x)`, the projection onto `[-c, c]` when `c ≥ 0`. -/
def clipE (c x : ℝ) : ℝ := max (-c) (min c x)

/-- The matrix obtained by applying the scalar clipping formula to every entry. -/
def clipMat {m k : Type*} (c : ℝ) (M : Matrix m k ℝ) : Matrix m k ℝ := M.map (clipE c)

section OneSize

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n p : ℕ}
  {Z : Ω → Matrix (Fin n) (Fin p) ℝ} {c C4 : ℝ}

/-- Independent identically distributed entries with the stated centering,
variance, fourth-moment, and almost sure support bounds at one size. -/
structure IidAS (P : Measure Ω) (n p : ℕ) (Z : Ω → Matrix (Fin n) (Fin p) ℝ) (χ C4 : ℝ) :
    Prop where
  c1 : IidEntries P n p Z C4
  bdd : ∀ᵐ ω ∂P, ∀ a b, |Z ω a b| ≤ χ

end OneSize

section Seq

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)} {p : ℕ → ℕ}
  {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ} {χ : ℕ → ℝ} {C4 cχ : ℝ}

/-- Measurable independent centered entries with second moment `1/n`,
fourth moment at most `C4/n²`, and almost sure bound `χ`, where
`n^(-1/2) ≤ χ ≤ 1` and the decay parameter is positive. -/
structure EntriesAS (μ : ∀ n, Measure (Ω n)) (p : ℕ → ℕ)
    (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ) (χ : ℕ → ℝ) (C4 cχ : ℝ) : Prop where
  C4_nonneg : 0 ≤ C4
  meas : ∀ n a b, Measurable fun ω => Z n ω a b
  indep : ∀ n, iIndepFun (fun (q : Sx p n) ω => Z n ω q.1 q.2) (μ n)
  mean : ∀ n a b, ∫ ω, Z n ω a b ∂μ n = 0
  var : ∀ n a b, ∫ ω, Z n ω a b ^ 2 ∂μ n = (n : ℝ)⁻¹
  fourth : ∀ n a b, ∫ ω, Z n ω a b ^ 4 ∂μ n ≤ C4 / (n : ℝ) ^ 2
  bdd : ∀ n, ∀ᵐ ω ∂μ n, ∀ a b, |Z n ω a b| ≤ χ n
  low : ∀ n : ℕ, (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ χ n
  le_one : ∀ n, χ n ≤ 1
  c_pos : 0 < cχ

/-- **The version of `Z`**: every entry is projected onto `[-χ_n, χ_n]`. -/
def clipZ (χ : ℕ → ℝ) (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ) (n : ℕ) (ω : Ω n) :
    Matrix (Fin n) (Fin (p n)) ℝ := clipMat (χ n) (Z n ω)

/-- Independent centered entries with normalized second and fourth moments,
almost sure bound `χ`, and `n^(-1/2) ≤ χ ≤ n^(-cχ)`. At each size the entries
are identically distributed or form the stated interpolation of two such arrays. -/
structure TruncAS (μ : ∀ n, Measure (Ω n)) (p : ℕ → ℕ)
    (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ) (χ : ℕ → ℝ) (C4 cχ : ℝ) : Prop where
  C4_nonneg : 0 ≤ C4
  c_pos : 0 < cχ
  meas : ∀ n a b, Measurable fun ω => Z n ω a b
  indep : ∀ n, iIndepFun (fun (q : Sx p n) ω => Z n ω q.1 q.2) (μ n)
  mean : ∀ n a b, ∫ ω, Z n ω a b ∂μ n = 0
  var : ∀ n a b, ∫ ω, Z n ω a b ^ 2 ∂μ n = (n : ℝ)⁻¹
  fourth : ∀ n a b, ∫ ω, Z n ω a b ^ 4 ∂μ n ≤ C4 / (n : ℝ) ^ 2
  bdd : ∀ n, ∀ᵐ ω ∂μ n, ∀ a b, |Z n ω a b| ≤ χ n
  low : ∀ n : ℕ, (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ χ n
  up : ∀ n : ℕ, χ n ≤ (n : ℝ) ^ (-cχ)
  shape : ∀ n, (∀ q q' : Sx p n,
      IdentDistrib (fun ω => Z n ω q.1 q.2) (fun ω => Z n ω q'.1 q'.2) (μ n) (μ n)) ∨
    ∃ (Z₁ Z₂ : Ω n → Matrix (Fin n) (Fin (p n)) ℝ) (i₀ : Fin n) (j₀ : Fin (p n)),
      IidAS (μ n) n (p n) Z₁ (χ n) C4 ∧ IidAS (μ n) n (p n) Z₂ (χ n) C4 ∧
        ∀ ω, Z n ω = interpM (Z₁ ω) (Z₂ ω) i₀ j₀

end Seq

end AnisotropicLocalLaws
