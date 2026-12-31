import AnisotropicLocalLaws.LocalLaw.EntrywiseCore
import AnisotropicLocalLaws.Truncation.AnisotropicTransfer

/-! # Summed truncation error bounds at one size

`truncModelZ` defines the normalized truncation for one model.
`TransferBound` records a probability bound for the sum of the bilinear and averaged errors.
`transfer_unit_sum` combines domination estimates at a common scale.
`transfer_bound_of_seq` gives the corresponding eventual bounds for members of a sequence.
-/

open MeasureTheory Filter
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

/-- The normalized matrix truncation at level `n^δ χ` for a model at one size. -/
noncomputable def truncModelZ {n : ℕ} (M : RowModel.{u} n) (δ : ℝ) :
    M.Ω → Matrix (Fin n) (Fin M.p) ℝ :=
  truncM M.μ M.Z ((n : ℝ) ^ δ * M.χ)

/-- At one size, the sum of the bilinear and averaged truncation differences
exceeds `n^ε/(n² Im z)` with probability at most n⁻ᴰ for every pair of real unit vectors. -/
def TransferBound {n : ℕ} (M : RowModel.{u} n) (δ ε D : ℝ) (z : ℂ) : Prop :=
  ∀ x y : Idx (Fin M.p) (Fin n) → ℝ, (∑ a, x a ^ 2) = 1 → (∑ a, y a ^ 2) = 1 →
    M.μ.real {ω | (n : ℝ) ^ ε * ((n : ℝ) ^ 2 * z.im)⁻¹ <
      ‖(fun a => (x a : ℂ)) ⬝ᵥ (Jmat M.B M.A z (M.Z ω) -
        Jmat M.B M.A z (truncModelZ M δ ω)).mulVec (fun a => (y a : ℂ))‖ +
      ‖mn M.B M.A z (M.Z ω) - mn M.B M.A z (truncModelZ M δ ω)‖} ≤ (n : ℝ) ^ (-D)

/-- Anisotropic and averaged domination at a common nonnegative scale imply
domination of their sum, uniformly over deterministic real unit vectors. -/
theorem transfer_unit_sum {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {U I : ℕ → Type*} [∀ n, Fintype (I n)]
    {K : ∀ n, U n → Ω n → Matrix (I n) (I n) ℂ} {m : ∀ n, U n → Ω n → ℝ}
    {ζ : ∀ n, U n → Ω n → ℝ} (hζ : ∀ n u ω, 0 ≤ ζ n u ω)
    (ha : ODomMat μ K ζ) (hm : SDom μ m ζ) :
    SDom μ (U := fun n => U n × {x : I n → ℝ // (∑ a, x a ^ 2) = 1} ×
        {y : I n → ℝ // (∑ a, y a ^ 2) = 1})
      (fun n u ω => ‖(fun a => ((u.2.1.1 a : ℝ) : ℂ)) ⬝ᵥ
        (K n u.1 ω).mulVec (fun a => ((u.2.2.1 a : ℝ) : ℂ))‖ + m n u.1 ω)
      (fun n u => ζ n u.1) := by
  have h1 := ha.comp (U' := fun n => U n × {x : I n → ℝ // (∑ a, x a ^ 2) = 1} ×
      {y : I n → ℝ // (∑ a, y a ^ 2) = 1}) (fun _ u => (u.1, u.2.1.1, u.2.2.1))
  have h1' := h1.mono_right (ζ' := fun n u => ζ n u.1) (fun _ u _ => by
    rw [u.2.1.2, u.2.2.2]
    norm_num)
  have h2 := hm.comp (U' := fun n => U n × {x : I n → ℝ // (∑ a, x a ^ 2) = 1} ×
      {y : I n → ℝ // (∑ a, y a ^ 2) = 1}) (fun _ u => u.1)
  refine SDom.of_const_mul (μ := μ)
    (ζ := fun n (u : U n × {x : I n → ℝ // (∑ a, x a ^ 2) = 1} ×
      {y : I n → ℝ // (∑ a, y a ^ 2) = 1}) ω => ζ n u.1 ω)
    2 (fun n u ω => hζ n u.1 ω) ?_
  simpa only [two_mul] using h1'.add h2

/-- Anisotropic and averaged truncation estimates for a sequence give the summed
unit-vector probability bound for its members, uniformly over the domain at large sizes. -/
theorem transfer_bound_of_seq {s : ∀ n, RowModel.{u} n} {N : ℕ} {S : ℕ → Set ℂ} {δ : ℝ}
    (hz : ∀ n, ∀ z ∈ S n, 0 < z.im)
    (ha : ODomMat (fun n => (s n).μ) (fun n (w : DomLab N S n) ω =>
        Jmat (s n).B (s n).A w.1 ((s n).Z ω) -
          Jmat (s n).B (s n).A w.1 (truncModelZ (s n) δ ω))
      (fun n w _ => ((n : ℝ) ^ 2 * w.1.im)⁻¹))
    (hm : SDom (fun n => (s n).μ) (fun n (w : DomLab N S n) ω =>
        ‖mn (s n).B (s n).A w.1 ((s n).Z ω) -
          mn (s n).B (s n).A w.1 (truncModelZ (s n) δ ω)‖)
      (fun n w _ => ((n : ℝ) ^ 2 * w.1.im)⁻¹))
    {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, N ≤ n → ∀ z ∈ S n, TransferBound (s n) δ ε D z := by
  have h := transfer_unit_sum (fun n w _ => by
    have := hz n w.1 w.2.2
    positivity) ha hm
  filter_upwards [h ε hε D hD] with n hn hnN z hzm x y hx hy
  exact hn (⟨z, hnN, hzm⟩, ⟨x, hx⟩, ⟨y, hy⟩)

end AnisotropicLocalLaws
