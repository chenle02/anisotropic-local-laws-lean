import AnisotropicLocalLaws.BoundedSupport.EdgeLawExample
import AnisotropicLocalLaws.Component.BulkExample
import AnisotropicLocalLaws.Eigenvalues.Atoms
import AnisotropicLocalLaws.Ridge.Regularized

/-! # Ridge models at a fixed size

`RidgeRow` collects a probability space, covariance, penalty, weight and random entries.
`ridgeFill` chooses identity matrices and independent signs.
`ridgeFill_modelAt` verifies the standing assumptions for this model, and
`ridgeFill_norm_inv` bounds its inverse covariance norm.
-/

open MeasureTheory Filter Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators MatrixOrder

universe u

namespace AnisotropicLocalLaws

/-- A ridge model at size n, with its probability space, dimensions, matrices and entry bound. -/
structure RidgeRow (n : ℕ) : Type (u + 1) where
  /-- The probability space. -/
  Ω : Type u
  [mΩ : MeasurableSpace Ω]
  /-- The probability measure. -/
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  /-- The number of columns. -/
  p : ℕ
  /-- The matrix `Σ`. -/
  Sg : Matrix (Fin p) (Fin p) ℝ
  /-- The matrix `V`. -/
  V : Matrix (Fin p) (Fin p) ℝ
  /-- The matrix between `Zᵀ` and `Z`. -/
  A : Matrix (Fin n) (Fin n) ℝ
  /-- The random matrix. -/
  Z : Ω → Matrix (Fin n) (Fin p) ℝ
  /-- The bound on the support of the entries in the standing assumptions. -/
  χ : ℝ

attribute [instance] RidgeRow.mΩ RidgeRow.prob

/-- The model with the additive matrix `B_V = Σ^{-1/2} V Σ^{-1/2}`. -/
noncomputable abbrev RidgeRow.toRow {n : ℕ} (M : RidgeRow.{u} n) : RowModel.{u} n :=
  RowModel.mk (n := n) M.Ω M.μ M.p (ridgeB (CFC.sqrt M.Sg) M.V) M.A M.Z M.χ

/-- The model with `p = n`, `Σ = V = A = I` and independent signs `± n^{-1/2}`. -/
noncomputable def ridgeFill (n : ℕ) : RidgeRow.{u} n where
  Ω := (radModel.{u} n).Ω
  μ := (radModel.{u} n).μ
  p := n
  Sg := 1
  V := 1
  A := 1
  Z := (radModel.{u} n).Z
  χ := (radModel.{u} n).χ

theorem ridgeB_one (n : ℕ) :
    ridgeB (CFC.sqrt (1 : Matrix (Fin n) (Fin n) ℝ)) 1 = 1 := by
  rw [CFC.sqrt_one, ridgeB, inv_one, one_mul, one_mul]

/-- The identity-matrix sign model satisfies the standing assumptions with `B = I`. -/
theorem ridgeFill_modelAt {τ₀ C4 cχ : ℝ} (hτ : 0 < τ₀) (hτ1 : τ₀ ≤ 1) (hC4 : 1 ≤ C4)
    (hc : 0 < cχ) (hc2 : cχ ≤ 1 / 2) (r : ℝ → ℝ → ℕ) (n : ℕ) :
    ModelAt (ridgeFill.{u} n).toRow τ₀ C4 cχ r := by
  have D := radModel_modelAt.{u} hτ hτ1 hC4 hc hc2 r n
  refine
    { symm_B := ?_
      symm_A := D.symm_A
      meas := D.meas
      int4 := D.int4
      mean := D.mean
      var := D.var
      fourth := D.fourth
      indep := D.indep
      ident := D.ident
      norm_A_low := D.norm_A_low
      norm_A := D.norm_A
      norm_B := ?_
      aspect_low := D.aspect_low
      aspect := D.aspect
      chi_low := D.chi_low
      chi_high := D.chi_high
      supp := D.supp }
  · show (ridgeB (CFC.sqrt (1 : Matrix (Fin n) (Fin n) ℝ)) 1)ᵀ =
      ridgeB (CFC.sqrt (1 : Matrix (Fin n) (Fin n) ℝ)) 1
    rw [ridgeB_one]
    exact Matrix.transpose_one
  · show ‖cx (ridgeB (CFC.sqrt (1 : Matrix (Fin n) (Fin n) ℝ)) 1)‖ ≤ τ₀⁻¹
    rw [ridgeB_one]
    exact D.norm_A

theorem ridgeFill_norm_inv {τ₀ : ℝ} (hτ : 0 < τ₀) (hτ1 : τ₀ ≤ 1) (n : ℕ) :
    ‖cx (ridgeFill.{u} n).Sg⁻¹‖ ≤ τ₀⁻¹ := by
  show ‖cx (1 : Matrix (Fin n) (Fin n) ℝ)⁻¹‖ ≤ τ₀⁻¹
  rw [inv_one]
  exact (radModel_modelAt.{u} (C4 := 1) (cχ := 1 / 2) hτ hτ1 le_rfl (by norm_num) le_rfl
    (fun _ _ => 0) n).norm_A

variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {p : ℕ → ℕ} {Sg V : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χ : ℕ → ℝ} {τ₀ C4 cχ τ : ℝ}

end AnisotropicLocalLaws
