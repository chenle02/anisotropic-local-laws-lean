import AnisotropicLocalLaws.Ridge.ScalarPreimage

/-! # Lower bounds for the deterministic support

`support_lower_bound` bounds the support using the least eigenvalue of B and the norm of A's
negative part. `ridge_support` applies this estimate to place the ridge support away from zero.
-/

open MeasureTheory Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator BigOperators MatrixOrder

namespace AnisotropicLocalLaws

/-- For symmetric B and A in nonempty finite dimensions, every point of the deterministic
support is at least `λ_min(B) - ‖A₋‖(1 + √(p/n))²`. -/
theorem support_lower_bound {p n : Type*} [Fintype p] [Fintype n]
    [DecidableEq p] [DecidableEq n] [Nonempty p] [Nonempty n]
    {B : Matrix p p ℝ} {A : Matrix n n ℝ} (hB : Bᵀ = B) (hA : Aᵀ = A)
    {x : ℝ} (hx : x ∈ (detLaw B A).support) :
    lamMin B - ‖cx A⁻‖ * (1 + √((Fintype.card p : ℝ) / Fintype.card n)) ^ 2 ≤ x := by
  have hBh : (cx B).IsHermitian := real_symmetric_matrix_hermitian B hB
  have hAh : (cx A).IsHermitian := real_symmetric_matrix_hermitian A hA
  have hv (j : p) : lamMin B ≤ hBh.eigenvalues j :=
    csInf_le (Matrix.finite_real_spectrum (A := B)).bddBelow
      ((mem_spectrum_iff_eig hBh _).mpr ⟨j, rfl⟩)
  have hd (i : n) : -‖cx A⁻‖ ≤ hAh.eigenvalues i :=
    (lamMin_iff hA _).mpr (by
      intro w
      simpa only [neg_mul] using negPart_quad hA w)
      _ ((mem_spectrum_iff_eig hAh _).mpr ⟨i, rfl⟩)
  have bound (a : ℝ) (ha : ‖cx A⁻‖ < a) :
      lamMin B - a * (1 + √((Fintype.card p : ℝ) / Fintype.card n)) ^ 2 ≤ x := by
    by_contra hn
    obtain ⟨h, hvh, hdh, he, hder⟩ := ridge_scalar_preimage (v := hBh.eigenvalues) (d := hAh.eigenvalues) hv
      ((norm_nonneg _).trans_lt ha) (fun i => by linarith [hd i]) (not_le.mp hn)
    have hadm : h ∈ admD B A := (mem_admD_iff_eig hBh hAh).mpr ⟨hvh, hdh⟩
    have hdp : h ∈ DomPlus B A := (mem_domPlus_iff_eig hBh hAh).mpr ⟨hadm, hder⟩
    have hnot := xReal_notMem_support hB hA hdp
    rw [xReal_eq_xEig hBh hAh hadm, he] at hnot
    exact hnot hx
  have hc : Continuous (fun a : ℝ => lamMin B -
      a * (1 + √((Fintype.card p : ℝ) / Fintype.card n)) ^ 2) := by fun_prop
  have hl : Tendsto (fun a : ℝ => lamMin B -
      a * (1 + √((Fintype.card p : ℝ) / Fintype.card n)) ^ 2)
      (𝓝[>] ‖cx A⁻‖) (𝓝 (lamMin B -
        ‖cx A⁻‖ * (1 + √((Fintype.card p : ℝ) / Fintype.card n)) ^ 2)) :=
    (hc.tendsto ‖cx A⁻‖).mono_left nhdsWithin_le_nhds
  apply le_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin] with a ha using bound a ha

/-- Positive definite covariance and penalty satisfying ridge positivity place the support
in `[2τ, ∞)` and give distance at least `2τ` from zero. -/
theorem ridge_support {p n : Type*} [Fintype p] [Fintype n]
    [DecidableEq p] [DecidableEq n] [Nonempty p] [Nonempty n]
    {Sg V : Matrix p p ℝ} {A : Matrix n n ℝ} {τ : ℝ}
    (hS : Sg.PosDef) (hV : V.PosDef) (hA : Aᵀ = A)
    (hpos : 2 * τ ≤ lamMin V * ‖cx Sg‖⁻¹ -
      ‖cx A⁻‖ * (1 + √((Fintype.card p : ℝ) / Fintype.card n)) ^ 2) :
    (∀ x ∈ (detLaw (ridgeB (CFC.sqrt Sg) V) A).support, 2 * τ ≤ x) ∧
      2 * τ ≤ Metric.infDist 0 (detLaw (ridgeB (CFC.sqrt Sg) V) A).support := by
  have hr := isRoot_sqrt hS
  have hVsym : Vᵀ = V := hV.1
  have hB : (ridgeB (CFC.sqrt Sg) V)ᵀ = ridgeB (CFC.sqrt Sg) V := ridgeB_symm hr hVsym
  have hV0 : 0 ≤ lamMin V := le_lamMin hVsym fun x => by
    simpa only [zero_mul, star_trivial] using hV.posSemidef.dotProduct_mulVec_nonneg x
  have hb : lamMin V * ‖cx Sg‖⁻¹ ≤ lamMin (ridgeB (CFC.sqrt Sg) V) :=
    le_lamMin hB (ridgeB_quad hr hVsym hV0)
  have hs : ∀ x ∈ (detLaw (ridgeB (CFC.sqrt Sg) V) A).support, 2 * τ ≤ x := by
    intro x hx
    have := support_lower_bound hB hA hx
    linarith
  refine ⟨hs, (Metric.le_infDist (Measure.nonempty_support
    (IsProbabilityMeasure.ne_zero _))).mpr fun x hx => ?_⟩
  rw [Real.dist_eq, zero_sub, abs_neg]
  exact (hs x hx).trans (le_abs_self x)

end AnisotropicLocalLaws
