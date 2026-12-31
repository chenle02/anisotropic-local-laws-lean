import AnisotropicLocalLaws.Dyson.SupportDecomposition
import AnisotropicLocalLaws.LinearStatistics.SupportBounds
import AnisotropicLocalLaws.LocalLaw.ExteriorAnisotropic

/-! # Support endpoints and distance bounds

`detEdges` is the set of endpoints of deterministic support intervals.
`detN_pos` proves that a nonzero population matrix gives at least one such interval.
`ModelSeq.kappa_add_eta_le` bounds the distance to these endpoints plus the spectral height.
-/


open MeasureTheory Filter Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section Matrix
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ}

omit [DecidableEq n] in
/-- A nonzero matrix has rank at least `1`. -/
theorem one_le_rank_of_ne_zero (hA0 : A ≠ 0) : 1 ≤ A.rank := by
  classical
  rw [Nat.one_le_iff_ne_zero]
  intro h
  apply hA0
  rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h
  have h2 : Matrix.toLin' A = 0 := by rw [Matrix.toLin'_apply']; exact h
  exact (LinearEquiv.map_eq_zero_iff _).mp h2

/-- The endpoints of the interval components of the deterministic support. -/
def detEdges (B : Matrix p p ℝ) (A : Matrix n n ℝ) : Set ℝ :=
  Set.range (endPt (detL B A) (detR B A))

variable [Nonempty p] [Nonempty n]

/-- For real symmetric data with nonzero `A`, the deterministic support has at least
one interval component. -/
theorem detN_pos (hB : Bᵀ = B) (hA : Aᵀ = A) (hA0 : A ≠ 0) : 0 < detN B A := by
  by_contra hne
  have h0 : detN B A = 0 := by omega
  have hemp : IsEmpty (Fin (detN B A)) := by rw [h0]; infer_instance
  have hsupp : (detLaw B A).support = (detAtoms B A : Set ℝ) := by
    rw [supp_eq_detLaw hB hA, iUnion_of_empty, union_empty]
  have h1 : (detLaw B A) (detAtoms B A : Set ℝ) = 1 := by
    rw [← hsupp]
    exact (mem_ae_iff_prob_eq_one Measure.isClosed_support.measurableSet).mp
      Measure.support_mem_ae
  have hsum : ∑ γ ∈ detAtoms B A, (detLaw B A).real {γ} = 1 := by
    rw [sum_measureReal_singleton, measureReal_def, h1, ENNReal.toReal_one]
  have hmass : ∀ γ ∈ detAtoms B A,
      (Fintype.card p : ℝ) * (detLaw B A).real {γ} = (kerDim B γ : ℝ) - A.rank := fun γ hγ => by
    have := lss_atom_mass hB hA ((mem_detAtoms hB hA).mp hγ)
    linarith
  have hBh : (cx B).IsHermitian := real_symmetric_matrix_hermitian B hB
  have hker : (∑ γ ∈ detAtoms B A, (kerDim B γ : ℝ)) ≤ Fintype.card p := by
    have h : ∑ γ ∈ detAtoms B A, kerDim B γ ≤ Fintype.card p := by
      calc ∑ γ ∈ detAtoms B A, kerDim B γ
          = ∑ γ ∈ detAtoms B A, (Finset.univ.filter fun i => hBh.eigenvalues i = γ).card :=
            Finset.sum_congr rfl fun γ _ => (lss_card_eig hB hBh γ).symm
        _ = (Finset.univ.filter fun i => hBh.eigenvalues i ∈ detAtoms B A).card :=
            Finset.sum_card_fiberwise_eq_card_filter _ _ _
        _ ≤ (Finset.univ : Finset p).card := Finset.card_filter_le _ _
        _ = Fintype.card p := Finset.card_univ
    exact_mod_cast h
  have hne' : (detAtoms B A).Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty] at hem
    rw [hem, Finset.sum_empty] at hsum
    exact zero_ne_one hsum
  have hr : (1 : ℝ) ≤ A.rank := by exact_mod_cast one_le_rank_of_ne_zero hA0
  have hc : (1 : ℝ) ≤ (detAtoms B A).card := by exact_mod_cast hne'.card_pos
  have key : (Fintype.card p : ℝ) =
      ∑ γ ∈ detAtoms B A, (kerDim B γ : ℝ) - (detAtoms B A).card * A.rank := by
    calc (Fintype.card p : ℝ)
        = Fintype.card p * ∑ γ ∈ detAtoms B A, (detLaw B A).real {γ} := by rw [hsum, mul_one]
      _ = ∑ γ ∈ detAtoms B A, ((kerDim B γ : ℝ) - A.rank) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl hmass
      _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have h2 : (1 : ℝ) ≤ (detAtoms B A).card * A.rank := one_le_mul_of_one_le_of_one_le hc hr
  linarith

/-- `ℰ` is not empty for real symmetric `A ≠ 0` and `B`. -/
theorem detEdges_nonempty (hB : Bᵀ = B) (hA : Aᵀ = A) (hA0 : A ≠ 0) : (detEdges B A).Nonempty :=
  ⟨_, ⟨(false, ⟨0, detN_pos hB hA hA0⟩), rfl⟩⟩

/-- Every support interval endpoint belongs to the deterministic support. -/
theorem detEdges_subset_support (hB : Bᵀ = B) (hA : Aᵀ = A) :
    detEdges B A ⊆ (detLaw B A).support := by
  rintro x ⟨⟨b, k⟩, rfl⟩
  have hk := (detComp_spec hB hA).1 k
  rw [supp_eq_detLaw hB hA]
  refine Or.inr (mem_iUnion.mpr ⟨k, ?_⟩)
  cases b
  · exact (left_mem_Icc.mpr hk.le : detL B A k ∈ Icc (detL B A k) (detR B A k))
  · exact (right_mem_Icc.mpr hk.le : detR B A k ∈ Icc (detL B A k) (detR B A k))

/-- With bounded matrix norms and aspect ratio and nonzero `A`, the distance from `E`
to the support endpoints is at most `|E| + lssC0 τ₀`. -/
theorem infDist_detEdges_le (hB : Bᵀ = B) (hA : Aᵀ = A) (hA0 : A ≠ 0) {τ₀ : ℝ} (h0 : 0 < τ₀)
    (h01 : τ₀ ≤ 1) (hnA : ‖cx A‖ ≤ τ₀⁻¹) (hnB : ‖cx B‖ ≤ τ₀⁻¹)
    (hy : (Fintype.card p : ℝ) / Fintype.card n ≤ τ₀⁻¹) (E : ℝ) :
    Metric.infDist E (detEdges B A) ≤ |E| + lssC0 τ₀ := by
  obtain ⟨x, hx⟩ := detEdges_nonempty hB hA hA0
  have h1 := lss_support_bound hB hA h0 h01 hnA hnB hy (detEdges_subset_support hB hA hx)
  refine (Metric.infDist_le_dist_of_mem hx).trans ?_
  rw [Real.dist_eq]
  have h2 : |E - x| ≤ |E| + |x| := by
    rw [abs_le]
    constructor <;> linarith [le_abs_self E, neg_abs_le E, le_abs_self x, neg_abs_le x]
  linarith

end Matrix

section Seq
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χ : ℕ → ℝ} {τ₀ C4 cχ τ τA : ℝ} {Atoms : ℕ → Set ℝ}

/-- The positive lower norm bound for `A` makes it nonzero at positive sizes. -/
theorem ModelSeq.A_ne_zero (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) {n : ℕ} (hn : 1 ≤ n) : A n ≠ 0 := by
  intro h
  have h1 := H.norm_A_low n hn
  rw [h, show cx (0 : Matrix (Fin n) (Fin n) ℝ) = 0 from Matrix.map_zero _ Complex.ofReal_zero,
    norm_zero] at h1
  exact absurd H.tau_pos (not_lt.mpr h1)

/-- On the common spectral domain, distance to the support endpoints plus height
is at most `2/τ + lssC0 τ₀` at positive sizes. -/
theorem ModelSeq.kappa_add_eta_le (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : z ∈ ThetaAll τ τA Atoms n) :
    Metric.infDist z.re (detEdges (B n) (A n)) + z.im ≤ 2 * τ⁻¹ + lssC0 τ₀ := by
  obtain ⟨_, _, -, y2⟩ := H.at_size hn
  have h := infDist_detEdges_le (H.symm_B n) (H.symm_A n) (H.A_ne_zero hn) H.tau_pos H.tau_lt.le
    (H.norm_A n) (H.norm_B n) y2 z.re
  linarith [hz.2.1, hz.2.2.2.1]

end Seq

end AnisotropicLocalLaws
