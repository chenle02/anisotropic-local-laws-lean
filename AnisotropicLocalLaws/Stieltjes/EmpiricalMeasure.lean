import Mathlib
import AnisotropicLocalLaws.Stieltjes.CauchyTransform

/-! # Empirical spectral measures and resolvent traces

`empiricalMeasure` assigns equal mass to a finite family of real points.
`isProbabilityMeasure_empiricalMeasure` gives total mass one for a nonempty family.
`stieltjes_empiricalMeasure` computes its transform as a normalized finite sum.
`complex_trace_spectrum` expresses the resolvent trace of a Hermitian matrix by its eigenvalues.
-/

open MeasureTheory Matrix
open scoped BigOperators ENNReal

noncomputable section

namespace AnisotropicLocalLaws.EmpiricalMeasure

/-- The empirical measure of a finite family of reals, `card⁻¹ ∑ δ_{v i}`. -/
noncomputable def empiricalMeasure {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    Measure ℝ :=
  (Fintype.card ι : ℝ≥0∞)⁻¹ • ∑ i : ι, Measure.dirac (v i)

theorem empiricalMeasure_univ {ι : Type*} [Fintype ι] [Nonempty ι] (v : ι → ℝ) :
    empiricalMeasure v Set.univ = 1 := by
  have hpos : (0 : ℕ) < Fintype.card ι := Fintype.card_pos
  have hne : (Fintype.card ι : ℝ≥0∞) ≠ 0 := by
    simp [Nat.cast_eq_zero, hpos.ne']
  have htop : (Fintype.card ι : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  simp only [empiricalMeasure, Measure.smul_apply, Measure.coe_finsetSum,
    Finset.sum_apply, measure_univ, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hne htop

/-- The empirical measure of a nonempty finite family is a probability measure. -/
theorem isProbabilityMeasure_empiricalMeasure {ι : Type*} [Fintype ι]
    [Nonempty ι] (v : ι → ℝ) : IsProbabilityMeasure (empiricalMeasure v) :=
  ⟨empiricalMeasure_univ v⟩

/-- Integration of any complex-valued function against the empirical measure
is the normalized finite sum of its values. -/
theorem integral_empiricalMeasure {ι : Type*} [Fintype ι] (v : ι → ℝ)
    (f : ℝ → ℂ) :
    ∫ x : ℝ, f x ∂(empiricalMeasure v) = (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, f (v i) := by
  have hint : ∀ i ∈ Finset.univ, Integrable f (Measure.dirac (v i)) := by
    intro i _
    exact integrable_dirac (by simp [enorm_eq_nnnorm])
  rw [empiricalMeasure, integral_smul_measure,
    integral_finsetSum_measure hint]
  simp only [integral_dirac]
  congr 1
  simp [ENNReal.toReal_inv]

/-- At every complex argument, the empirical Stieltjes transform is the
normalized sum of the scalar inverse kernels, using Lean’s total inverse. -/
theorem stieltjes_empiricalMeasure {ι : Type*} [Fintype ι] (v : ι → ℝ) (z : ℂ) :
    AnisotropicLocalLaws.StieltjesTransform.stieltjes (empiricalMeasure v) z
      = (Fintype.card ι : ℂ)⁻¹ * ∑ i : ι, ((v i : ℂ) - z)⁻¹ := by
  rw [AnisotropicLocalLaws.StieltjesTransform.stieltjes_apply,
    integral_empiricalMeasure v]
  simp [Complex.real_smul]

/-- Away from the eigenvalues of a Hermitian matrix, its resolvent trace
is the sum of the scalar inverse kernels of the eigenvalues. -/
theorem complex_trace_spectrum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℂ) (hX : X.IsHermitian) (z : ℂ)
    (hz : ∀ i, (hX.eigenvalues i : ℂ) - z ≠ 0) :
    Matrix.trace ((X - z • 1)⁻¹) = ∑ i, ((hX.eigenvalues i : ℂ) - z)⁻¹ := by
  let U := hX.eigenvectorUnitary
  let a : ι → ℂ := fun i => (hX.eigenvalues i : ℂ) - z
  have hu : (U : Matrix ι ι ℂ) * star (U : Matrix ι ι ℂ) = 1 :=
    Unitary.coe_mul_star_self U
  have hv : star (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ) = 1 :=
    Unitary.coe_star_mul_self U
  have hd : diagonal a = diagonal (RCLike.ofReal ∘ hX.eigenvalues) - z • 1 := by
    ext i j
    by_cases h : i = j
    · subst j; simp [a]
    · simp [h]
  have hs : X - z • 1 = (U : Matrix ι ι ℂ) * diagonal a * star (U : Matrix ι ι ℂ) := by
    change X - z • 1 = Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U (diagonal a)
    rw [hd, map_sub, map_smul, map_one, ← hX.spectral_theorem]
  have hi : (diagonal a)⁻¹ = diagonal (fun i => (a i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [diagonal_mul_diagonal]
    simp [a, hz]
  rw [hs, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    Matrix.inv_eq_right_inv hu, Matrix.inv_eq_right_inv hv, hi]
  rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, hv, one_mul, Matrix.trace_diagonal]

end AnisotropicLocalLaws.EmpiricalMeasure
