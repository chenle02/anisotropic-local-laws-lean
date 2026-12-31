import Mathlib
import ChallengeDefs.Truncation.Entry

/-! Definitions copied from `AnisotropicLocalLaws.Truncation.Matrix` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Finset ProbabilityTheory

open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section OneSize

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Independent identically distributed centered entries with variance 1/n,
integrable fourth powers, and fourth moments at most `C4/n²`. -/
structure IidEntries (P : Measure Ω) (n p : ℕ) (Z : Ω → Matrix (Fin n) (Fin p) ℝ) (C4 : ℝ) : Prop where
  entry : ∀ a b, NormalizedEntry P (fun ω => Z ω a b) n C4
  indep : iIndepFun (fun (q : Fin n × Fin p) ω => Z ω q.1 q.2) P
  ident : ∀ q q' : Fin n × Fin p,
    IdentDistrib (fun ω => Z ω q.1 q.2) (fun ω => Z ω q'.1 q'.2) P P

/-- `max_{i,j} |M_ij|` (zero for an empty matrix). -/
noncomputable def maxE {n p : ℕ} (M : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  ⨆ q : Fin n × Fin p, |M q.1 q.2|

variable {P : Measure Ω} [IsProbabilityMeasure P] {n p : ℕ} {Z : Ω → Matrix (Fin n) (Fin p) ℝ}
  {C4 t : ℝ}

/-- The matrix obtained by truncating, centering, and normalizing each entry at level t. -/
noncomputable def truncM (P : Measure Ω) (Z : Ω → Matrix (Fin n) (Fin p) ℝ) (t : ℝ) (ω : Ω) :
    Matrix (Fin n) (Fin p) ℝ :=
  Matrix.of fun a b => truncE P (fun ω => Z ω a b) n t ω

end OneSize

section Rand

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- A positive tail exponent, deterministic bounds `n^(-1/2) ≤ χ ≤ n^(-cχ)`, and
stochastic domination of the maximum entry by χ. -/
structure EntryTailControl (μ : ∀ n, Measure (Ω n)) (p : ℕ → ℕ)
    (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ) (χ : ℕ → ℝ) (cχ : ℝ) : Prop where
  c_pos : 0 < cχ
  low : ∀ n : ℕ, (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ χ n
  high : ∀ n : ℕ, χ n ≤ (n : ℝ) ^ (-cχ)
  supp : SDom μ (U := fun _ => Unit) (fun n _ ω => maxE (Z n ω)) (fun n _ _ => χ n)

/-- The normalized matrix truncation at level `n^ε χ`. -/
noncomputable def truncZ (μ : ∀ n, Measure (Ω n)) {p : ℕ → ℕ}
    (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ) (χ : ℕ → ℝ) (ε : ℝ) (n : ℕ) (ω : Ω n) :
    Matrix (Fin n) (Fin (p n)) ℝ :=
  truncM (μ n) (Z n) ((n : ℝ) ^ ε * χ n) ω

variable {μ : ∀ n, Measure (Ω n)} {p : ℕ → ℕ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χ : ℕ → ℝ} {C4 cχ ε : ℝ}

variable [∀ n, IsProbabilityMeasure (μ n)]

end Rand

end AnisotropicLocalLaws
