import AnisotropicLocalLaws.Comparison.SelfConsistent
import AnisotropicLocalLaws.Fluctuation.TruncatedEntries

/-! # Interpolating ensembles and their moment maxima

`CmpFam` specifies a family linked by single-entry replacements with matching moments.
`cmpMomS` and `cmpMomY` define diagonal and averaged resolvent moments.
`cmpM₂` takes the maximum diagonal moment over indices and replacement sets.
-/


open MeasureTheory Filter Finset ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section Fam
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- **An interpolating family.** `W n T` is a random matrix for every set `T` of entries. Adding
`q ∉ T` to `T` replaces the entry `q` of `W n T` by `ξ n q`. -/
structure CmpFam (μ : ∀ n, Measure (Ω n)) (p : ℕ → ℕ)
    (W : ∀ n, Finset (Sx p n) → Ω n → Matrix (Fin n) (Fin (p n)) ℝ)
    (ξ : ∀ n, Sx p n → Ω n → ℝ) (χ : ℕ → ℝ) (C4 c : ℝ) : Prop where
  /-- The new entries are measurable. -/
  meas_ξ : ∀ n q, Measurable (ξ n q)
  /-- Every selection of replacement sets satisfies the common bounded entry assumptions. -/
  entries : ∀ T : ∀ n, Finset (Sx p n), Entries μ p (fun n => W n (T n)) χ C4 c
  /-- The entry bound is at most `n^(-c)` for sufficiently large sizes. -/
  level : ∀ᶠ n : ℕ in atTop, χ n ≤ (n : ℝ) ^ (-c)
  /-- Adding an entry index replaces that coordinate by the new random entry. -/
  insert_eq : ∀ n (T : Finset (Sx p n)), ∀ q ∉ T, ∀ ω,
    W n (insert q T) ω = replaceRealEntry (W n T ω) q.1 q.2 (ξ n q ω)
  /-- The remaining coordinates are independent of the old entry. -/
  indep_old : ∀ n (T : Finset (Sx p n)), ∀ q ∉ T,
    IndepFun (fun ω => dropE (W n T ω) q) (fun ω => W n T ω q.1 q.2) (μ n)
  /-- The remaining coordinates are independent of the new entry. -/
  indep_new : ∀ n (T : Finset (Sx p n)), ∀ q ∉ T,
    IndepFun (fun ω => dropE (W n T ω) q) (ξ n q) (μ n)
  /-- The old and new entries have equal moments through order four. -/
  moments : ∀ n (T : Finset (Sx p n)), ∀ q ∉ T, ∀ k ∈ Finset.Icc 1 4,
    ∫ ω, W n T ω q.1 q.2 ^ k ∂(μ n) = ∫ ω, ξ n q ω ^ k ∂(μ n)
  /-- The new entries are bounded almost surely by `χ`. -/
  bdd_ξ : ∀ n q, ∀ᵐ ω ∂(μ n), |ξ n q ω| ≤ χ n

variable (μ : ∀ n, Measure (Ω n)) {p : ℕ → ℕ} (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
  (A : ∀ n, Matrix (Fin n) (Fin n) ℝ)
  (W : ∀ n, Finset (Sx p n) → Ω n → Matrix (Fin n) (Fin (p n)) ℝ)

/-- `E s_a(W T)^(2l)` at the point `z`, with `s_a = Im J_aa / (n η)`. -/
noncomputable def cmpMomS (l n : ℕ) (z : ℂ) (a : Ix p n) (T : Finset (Sx p n)) : ℝ :=
  ∫ ω, ((Jmat (B n) (A n) z (W n T ω) a a).im / ((n : ℝ) * z.im)) ^ (2 * l) ∂(μ n)

/-- `E |m_n(W T) - m|^(2l)` at the point `z`. -/
noncomputable def cmpMomY (l n : ℕ) (z : ℂ) (T : Finset (Sx p n)) : ℝ :=
  ∫ ω, ‖mn (B n) (A n) z (W n T ω) - mdet (B n) (A n) z‖ ^ (2 * l) ∂(μ n)

/-- `M₁ = max_T E |m_n(W T) - m|^(2l)`. -/
noncomputable def cmpM₁ (l n : ℕ) (z : ℂ) : ℝ :=
  famMax fun (_ : Unit) (T : Finset (Sx p n)) => cmpMomY μ B A W l n z T

open Classical in
/-- The maximum diagonal moment over indices and replacement sets, with value zero
when the matrix index type is empty. -/
noncomputable def cmpM₂ (l n : ℕ) (z : ℂ) : ℝ :=
  if _h : Nonempty (Ix p n) then famMax (cmpMomS μ B A W l n z) else 0

theorem cmpM₂_eq (l n : ℕ) (z : ℂ) [Nonempty (Ix p n)] :
    cmpM₂ μ B A W l n z = famMax (cmpMomS μ B A W l n z) := dite_eq_left ‹_›

theorem cmpMomS_le_cmpM₂ (l n : ℕ) (z : ℂ) (a : Ix p n) (T : Finset (Sx p n)) :
    cmpMomS μ B A W l n z a T ≤ cmpM₂ μ B A W l n z := by
  have : Nonempty (Ix p n) := ⟨a⟩
  rw [cmpM₂_eq]
  exact le_famMax (cmpMomS μ B A W l n z) a T

theorem cmpMomY_le_cmpM₁ (l n : ℕ) (z : ℂ) (T : Finset (Sx p n)) :
    cmpMomY μ B A W l n z T ≤ cmpM₁ μ B A W l n z :=
  le_famMax (fun (_ : Unit) (T : Finset (Sx p n)) => cmpMomY μ B A W l n z T) () T

end Fam

end AnisotropicLocalLaws
