import AnisotropicLocalLaws.BoundedSupport.EdgeLaw
import AnisotropicLocalLaws.SampleNorm.OperatorNorm

/-! # Two-sided imaginary-part scale near a regular edge

`edgeX` selects the square-root scale inside the support and the height divided by
that scale outside the support.
`EdgeData.im_two_sided` compares the scalar imaginary part with this piecewise scale.
-/


open MeasureTheory ProbabilityTheory Filter Metric Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators Topology

namespace AnisotropicLocalLaws

theorem edgeCM_pos {τ₀ τ : ℝ} (h0 : 0 < τ₀) (h : 0 < τ) : 0 < edgeCM τ₀ τ := by
  have := edgeL_pos h0 h
  exact lt_max_of_lt_left (by positivity)

section Law
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χ : ℕ → ℝ} {C4 cχ : ℝ}

open Classical in
/-- The size of `Im m` near the edge: `√(κ + η)` for `E ∈ supp F`, `η/√(κ + η)` otherwise. -/
noncomputable def edgeX (F : Measure ℝ) (e : ℝ) (z : ℂ) : ℝ :=
  if z.re ∈ F.support then √(|z.re - e| + z.im) else z.im / √(|z.re - e| + z.im)

/-- Near a regular edge, the scalar imaginary part is bounded above and below
by the defined constants times `edgeX`. -/
theorem EdgeData.im_two_sided {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p]
    [DecidableEq n] {B : Matrix p p ℝ} {A : Matrix n n ℝ} {τ₀ τ e he : ℝ}
    (H : EdgeData B A τ₀ τ e he) {τ' : ℝ} (hτ' : τ' ≤ edgeTau τ₀ τ) {z : ℂ}
    (hz : z ∈ ThetaEdge τ τ' e) :
    edgeClo τ₀ τ * edgeX (detLaw B A) e z ≤ (mdet B A z).im ∧
      (mdet B A z).im ≤ edgeCup τ₀ τ * edgeX (detLaw B A) e z := by
  obtain ⟨_, _⟩ := H.nonempty
  have hF : IsSpecMeasure B A (detLaw B A) :=
    ⟨inferInstance, mdet_rep H.symm_B H.symm_A⟩
  obtain ⟨-, -, h1, h2⟩ := (regular_edge_bounds H hF).2.1 _ (edgeTau_pos H.tau0_pos H.tau_pos)
    le_rfl z ⟨hz.1, hz.2.1.trans hτ', hz.2.2⟩
  unfold edgeX
  split_ifs with hs
  · exact (h1 hs).1
  · exact (h2 hs).1

end Law

end AnisotropicLocalLaws
