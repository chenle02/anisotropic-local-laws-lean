import AnisotropicLocalLaws.Dyson.SupportDecomposition

/-! # The real Dyson map at negative infinity

`tendsto_pbTrace_atBot` gives decay of the real trace transform at negative infinity.
`tendsto_xEig_atBot` shows that the real Dyson map tends to negative infinity there.
`isOpen_admD` proves openness of the admissible real parameter domain.
-/

open MeasureTheory Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

open TraceFunctional (pbTrace)

section Scalar
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- `(a - h)⁻¹ → 0` as `h → -∞`. -/
theorem tendsto_inv_sub_atBot (a : ℝ) : Tendsto (fun h : ℝ => (a - h)⁻¹) atBot (𝓝 0) :=
  (tendsto_atTop_add_const_left atBot a tendsto_neg_atBot_atTop).inv_tendsto_atTop

/-- `m̃(h) → 0` as `h → -∞`. -/
theorem tendsto_pbTrace_atBot (N : ℝ) (v : ι → ℝ) : Tendsto (pbTrace N v) atBot (𝓝 0) := by
  have h := (tendsto_finsetSum Finset.univ fun j _ => tendsto_inv_sub_atBot (v j)).const_mul N⁻¹
  rw [Finset.sum_const_zero, mul_zero] at h
  exact h

/-- `1 + a m̃(h) → 1` as `h → -∞`. -/
theorem tendsto_one_add_atBot (N : ℝ) (v : ι → ℝ) (a : ℝ) :
    Tendsto (fun h => 1 + a * pbTrace N v h) atBot (𝓝 1) := by
  simpa using ((tendsto_pbTrace_atBot N v).const_mul a).const_add 1

/-- `x(h) → -∞` as `h → -∞`. -/
theorem tendsto_xEig_atBot (N : ℝ) (v : ι → ℝ) (d : κ → ℝ) :
    Tendsto (xEig N v d) atBot atBot := by
  have h1 := (tendsto_finsetSum Finset.univ fun i _ =>
    ((tendsto_one_add_atBot N v (d i)).inv₀ one_ne_zero).const_mul (d i)).const_mul N⁻¹
  exact (tendsto_id.atBot_add h1).congr fun h => rfl

end Scalar

section Matrix
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ}

/-- **`𝒟` is open.** -/
theorem isOpen_admD (hB : Bᵀ = B) (hA : Aᵀ = A) : IsOpen (admD B A) := by
  have hBh : (cx B).IsHermitian := real_symmetric_matrix_hermitian B hB
  have hAh : (cx A).IsHermitian := real_symmetric_matrix_hermitian A hA
  rw [isOpen_iff_mem_nhds]
  intro h hh
  filter_upwards [admD_eventually hBh hAh hh] with t ht using ht

variable [Nonempty p] [Nonempty n]

end Matrix

end AnisotropicLocalLaws
