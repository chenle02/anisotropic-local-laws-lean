import AnisotropicLocalLaws.LocalLaw.UniformFullSpectrum
import AnisotropicLocalLaws.LocalLaw.UniformOutsideSpectrum
import AnisotropicLocalLaws.Probability.MaximumBounds

/-! # From anisotropic tails to entrywise tails

`entryError` is J - Π and `MatrixEntryTails` records entrywise probability bounds.
`entrywise_bound_of_aniso` obtains these bounds by a finite union estimate,
including coefficients in any deterministic real orthonormal basis.
`entrywise_card_pairs` bounds the number of index pairs using the aspect ratio.
-/

open MeasureTheory Filter Finset
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

/-- The resolvent error matrix J - Π at one size. -/
noncomputable def entryError {n : ℕ} (M : RowModel.{u} n) (z : ℂ) (ω : M.Ω) :
    Matrix (Idx (Fin M.p) (Fin n)) (Idx (Fin M.p) (Fin n)) ℂ :=
  Jmat M.B M.A z (M.Z ω) - Pimat M.B M.A z (mdet M.B M.A z)

/-- Probability bounds for individual entries and their maximum, and for the maximum
of matrix coefficients in each deterministic real orthonormal basis. -/
def MatrixEntryTails {Ω I : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [Fintype I]
    (K : Ω → Matrix I I ℂ) (n : ℕ) (ε D ζ : ℝ) : Prop :=
  (∀ a b, μ.real {ω | (n : ℝ) ^ ε * ζ < ‖K ω a b‖} ≤ (n : ℝ) ^ (-D)) ∧
  μ.real {ω | (n : ℝ) ^ ε * ζ < ⨆ q : I × I, ‖K ω q.1 q.2‖} ≤ (n : ℝ) ^ (-D) ∧
  ∀ b : OrthonormalBasis I ℝ (EuclideanSpace ℝ I),
    μ.real {ω | (n : ℝ) ^ ε * ζ < ⨆ q : I × I,
      ‖(fun a => ((b q.1 a : ℝ) : ℂ)) ⬝ᵥ
        (K ω).mulVec (fun a => ((b q.2 a : ℝ) : ℂ))‖} ≤ (n : ℝ) ^ (-D)

/-- Entrywise probability bounds for J - Π at cutoff `n^ε ζ`. -/
def EntrywiseBound {n : ℕ} (M : RowModel.{u} n) (ε D : ℝ) (z : ℂ) (ζ : ℝ) : Prop :=
  MatrixEntryTails M.μ (entryError M z) n ε D ζ

private theorem finite_max_tail {Ω I : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] [Fintype I] {n : ℕ} {ε D ζ : ℝ} (hn : (1 : ℝ) ≤ n)
    (hc : (Fintype.card I : ℝ) ≤ (n : ℝ) ^ (4 : ℝ)) (hζ : 0 ≤ ζ)
    (f : I → Ω → ℝ)
    (h : ∀ i, μ.real {ω | (n : ℝ) ^ ε * ζ < f i ω} ≤ (n : ℝ) ^ (-(D + 4))) :
    μ.real {ω | (n : ℝ) ^ ε * ζ < ⨆ i, f i ω} ≤ (n : ℝ) ^ (-D) := by
  classical
  have hs : {ω | (n : ℝ) ^ ε * ζ < ⨆ i, f i ω} ⊆
      ⋃ i ∈ (univ : Finset I), {ω | (n : ℝ) ^ ε * ζ < f i ω} := by
    intro ω hω
    change (n : ℝ) ^ ε * ζ < ⨆ i, f i ω at hω
    rcases isEmpty_or_nonempty I with hI | hI
    · rw [Real.iSup_of_isEmpty] at hω
      exact False.elim (not_lt_of_ge
        (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) hζ) hω)
    · obtain ⟨i, hi⟩ := exists_lt_of_lt_ciSup hω
      exact Set.mem_iUnion₂.mpr ⟨i, mem_univ i, hi⟩
  calc μ.real {ω | (n : ℝ) ^ ε * ζ < ⨆ i, f i ω}
      ≤ μ.real (⋃ i ∈ (univ : Finset I), {ω | (n : ℝ) ^ ε * ζ < f i ω}) := measureReal_mono hs (measure_ne_top _ _)
    _ ≤ ∑ i, μ.real {ω | (n : ℝ) ^ ε * ζ < f i ω} := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _i : I, (n : ℝ) ^ (-(D + 4)) := sum_le_sum fun i _ => h i
    _ = (Fintype.card I : ℝ) * (n : ℝ) ^ (-(D + 4)) := by simp
    _ ≤ (n : ℝ) ^ (-D) := by simpa using card_mul_rpow_le (D := D) hn hc

private theorem matrix_entry_tails_of_aniso {Ω I : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] [Fintype I] [DecidableEq I]
    {K : Ω → Matrix I I ℂ} {n : ℕ} {ε D ζ : ℝ} (hn : (1 : ℝ) ≤ n)
    (hc : (Fintype.card (I × I) : ℝ) ≤ (n : ℝ) ^ (4 : ℝ)) (hζ : 0 ≤ ζ)
    (h : ∀ x y : I → ℝ,
      μ.real {ω | (n : ℝ) ^ ε * (ζ * (√(∑ a, x a ^ 2) * √(∑ a, y a ^ 2))) <
        ‖(fun a => (x a : ℂ)) ⬝ᵥ (K ω).mulVec (fun a => (y a : ℂ))‖} ≤
          (n : ℝ) ^ (-(D + 4))) : MatrixEntryTails μ K n ε D ζ := by
  have hb : ∀ b : OrthonormalBasis I ℝ (EuclideanSpace ℝ I),
      μ.real {ω | (n : ℝ) ^ ε * ζ < ⨆ q : I × I,
        ‖(fun a => ((b q.1 a : ℝ) : ℂ)) ⬝ᵥ
          (K ω).mulVec (fun a => ((b q.2 a : ℝ) : ℂ))‖} ≤ (n : ℝ) ^ (-D) := by
    intro b
    apply finite_max_tail μ hn hc hζ
    intro q
    have hs : ∀ i, √(∑ a, (b i a : ℝ) ^ 2) = 1 := fun i => by
      rw [← EuclideanSpace.real_norm_sq_eq, b.norm_eq_one i]
      norm_num
    simpa only [hs, one_mul, mul_one] using h (fun a => b q.1 a) (fun a => b q.2 a)
  have hmax : μ.real {ω | (n : ℝ) ^ ε * ζ < ⨆ q : I × I, ‖K ω q.1 q.2‖} ≤
      (n : ℝ) ^ (-D) := by
    simpa only [bilin_basisFun] using hb (EuclideanSpace.basisFun I ℝ)
  refine ⟨?_, hmax, hb⟩
  intro a b
  refine (measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)).trans hmax
  change (n : ℝ) ^ ε * ζ < ‖K ω a b‖ at hω
  change (n : ℝ) ^ ε * ζ < ⨆ q : I × I, ‖K ω q.1 q.2‖
  exact lt_of_lt_of_le hω (le_ciSup (Finite.bddAbove_range (fun q : I × I => ‖K ω q.1 q.2‖)) (a, b))

/-- An anisotropic tail bound with exponent D + 4 gives entrywise tails with exponent D
when there are at most n⁴ index pairs and the scale is nonnegative. -/
theorem entrywise_bound_of_aniso {n : ℕ} {M : RowModel.{u} n} {ε D : ℝ} {z : ℂ} {ζ : ℝ}
    (hn : (1 : ℝ) ≤ n)
    (hc : (Fintype.card (Idx (Fin M.p) (Fin n) × Idx (Fin M.p) (Fin n)) : ℝ) ≤
      (n : ℝ) ^ (4 : ℝ)) (hζ : 0 ≤ ζ)
    (h : ∀ x y : Idx (Fin M.p) (Fin n) → ℝ,
      M.μ.real {ω | (n : ℝ) ^ ε * (ζ * (√(∑ a, x a ^ 2) * √(∑ a, y a ^ 2))) <
        ‖(fun a => (x a : ℂ)) ⬝ᵥ (entryError M z ω).mulVec (fun a => (y a : ℂ))‖} ≤
          (n : ℝ) ^ (-(D + 4))) : EntrywiseBound M ε D z ζ :=
  matrix_entry_tails_of_aniso M.μ hn hc hζ h

/-- The standing aspect ratio bound gives at most n⁴ pairs of matrix indices once
n exceeds the stated threshold. -/
theorem entrywise_card_pairs {n : ℕ} {M : RowModel.{u} n} {τ₀ C4 cχ : ℝ} {r : ℝ → ℝ → ℕ}
    (H : ModelAt M τ₀ C4 cχ r) (hn : Nat.ceil (τ₀⁻¹ + 2) ≤ n) (hn1 : (1 : ℝ) ≤ n) :
    (Fintype.card (Idx (Fin M.p) (Fin n) × Idx (Fin M.p) (Fin n)) : ℝ) ≤
      (n : ℝ) ^ (4 : ℝ) := by
  have hn' : τ₀⁻¹ + 2 ≤ (n : ℝ) := Nat.ceil_le.mp hn
  have hI : (Fintype.card (Idx (Fin M.p) (Fin n)) : ℝ) ≤ (n : ℝ) ^ 2 := by
    have he : (Fintype.card (Idx (Fin M.p) (Fin n)) : ℝ) = M.p + (n + n) := by
      simp [Fintype.card_sum]
    rw [he]
    nlinarith [H.aspect]
  rw [Fintype.card_prod, Nat.cast_mul]
  calc _ ≤ ((n : ℝ) ^ 2) * ((n : ℝ) ^ 2) :=
      mul_le_mul hI hI (Nat.cast_nonneg _) (by positivity)
    _ = (n : ℝ) ^ (4 : ℝ) := by norm_cast; ring

end AnisotropicLocalLaws
