import AnisotropicLocalLaws.Dyson.IntervalInDomain
import AnisotropicLocalLaws.Edge.RegularEdge

/-! # Analytic and derivative bounds near regular edges

`edge_step1` bounds the edge parameter and the auxiliary inverse.
`edge_step2` controls inverse norms and the analytic map on a neighborhood of that parameter.
`edge_derivs` identifies its value, critical derivative, and second derivative.
-/


open Metric Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators Topology ComplexConjugate

namespace AnisotropicLocalLaws

open EdgeBranch (pC)
open EdgeCoefficients (cQA cBeta)

/-- The constant `2 * (τ₀⁻¹ + 4*τ₀⁻² + 1)^2 / τ^2` for the auxiliary inverse bound. -/
noncomputable def edgeL (τ₀ τ : ℝ) : ℝ := 2 * (τ₀⁻¹ + 4 * τ₀⁻¹ ^ 2 + 1) ^ 2 / τ ^ 2

/-- `r₁ = min(τ/2, τ₀²τ²/(8L))`. -/
noncomputable def edgeR1 (τ₀ τ : ℝ) : ℝ := min (τ / 2) (τ₀ ^ 2 * τ ^ 2 / (8 * edgeL τ₀ τ))

/-- `K₀ = 4τ₀⁻² + 1 + 2Lτ₀⁻¹`. -/
noncomputable def edgeK0 (τ₀ τ : ℝ) : ℝ := 4 * τ₀⁻¹ ^ 2 + 1 + 2 * edgeL τ₀ τ * τ₀⁻¹

theorem edgeL_pos {τ₀ τ : ℝ} (h0 : 0 < τ₀) (h : 0 < τ) : 0 < edgeL τ₀ τ := by
  unfold edgeL; positivity

theorem edgeR1_pos {τ₀ τ : ℝ} (h0 : 0 < τ₀) (h : 0 < τ) : 0 < edgeR1 τ₀ τ := by
  have := edgeL_pos h0 h
  unfold edgeR1; exact lt_min (by positivity) (by positivity)

theorem edgeK0_pos {τ₀ τ : ℝ} (h0 : 0 < τ₀) (h : 0 < τ) : 0 < edgeK0 τ₀ τ := by
  have := edgeL_pos h0 h
  unfold edgeK0; positivity

section Scalar
variable {ι κ : Type*} [Fintype ι] [Fintype κ] {N : ℝ} {v : ι → ℝ} {d : κ → ℝ}

theorem norm_average_le (hN : 0 < N) {C : ℝ} (f : ι → ℂ) (hf : ∀ i, ‖f i‖ ≤ C) :
    ‖(N : ℂ)⁻¹ * ∑ i, f i‖ ≤ (Fintype.card ι : ℝ) / N * C := by
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hN.le]
  have h := (norm_sum_le Finset.univ f).trans (Finset.sum_le_sum fun i _ => hf i)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  calc _ ≤ N⁻¹ * ((Fintype.card ι : ℝ) * C) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

/-- `z' = 1 - β(m̃) m̃'`. -/
theorem hasDerivAt_zt_eig {h : ℂ} (hv : ∀ j, (v j : ℂ) - h ≠ 0)
    (hd : ∀ i, 1 + (d i : ℂ) * pC N v h ≠ 0) :
    HasDerivAt (fun h => h + cQA N d (pC N v h))
      (1 + -cBeta N d (pC N v h) * ((N : ℂ)⁻¹ * ∑ i, (((v i : ℂ) - h) ^ 2)⁻¹)) h :=
  (hasDerivAt_id h).add ((EdgeCoefficients.hasDerivAt_cQA N d hd).comp h
    (EdgeBranch.pC_hasDerivAt N v hv))

/-- `|hₑ| ≤ 4T²` at a critical point of `z`, when `|b_j|, |a_i|, y ≤ T`, `1 ≤ T`. -/
theorem crit_bound (hN : 0 < N) (hκ : (Fintype.card κ : ℝ) = N) {T h : ℝ} (hT : 1 ≤ T)
    (hv : ∀ j, |v j| ≤ T) (hd : ∀ i, |d i| ≤ T) (hy : (Fintype.card ι : ℝ) / N ≤ T)
    (hcrit : cBeta N d (pC N v h) * ((N : ℂ)⁻¹ * ∑ i, (((v i : ℂ) - h) ^ 2)⁻¹) = 1) :
    |h| ≤ 4 * T ^ 2 := by
  by_contra hcon
  rw [not_le] at hcon
  have hT0 : 0 < T := by linarith
  have hh0 : 0 < |h| := lt_trans (by positivity) hcon
  have hTT : T ≤ T ^ 2 := by nlinarith
  have hgap : ∀ j, |h| / 2 ≤ ‖(v j : ℂ) - h‖ := by
    intro j
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h1 := abs_sub_abs_le_abs_sub h (v j)
    rw [abs_sub_comm] at h1
    have h2 := hv j
    linarith
  have hy0 : 0 ≤ (Fintype.card ι : ℝ) / N := by positivity
  have hm : ‖pC N v h‖ ≤ T * (2 / |h|) := by
    refine (norm_average_le hN _ (C := 2 / |h|) fun j => ?_).trans
      (mul_le_mul_of_nonneg_right hy (by positivity))
    rw [norm_inv]
    refine (inv_anti₀ (by positivity) (hgap j)).trans (le_of_eq (by rw [inv_div]))
  have hα : ‖(N : ℂ)⁻¹ * ∑ i, (((v i : ℂ) - h) ^ 2)⁻¹‖ ≤ T * (4 / |h| ^ 2) := by
    refine (norm_average_le hN _ (C := 4 / |h| ^ 2) fun j => ?_).trans
      (mul_le_mul_of_nonneg_right hy (by positivity))
    rw [norm_inv, norm_pow]
    refine (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (hgap j) 2)).trans
      (le_of_eq (by field_simp; norm_num))
  have hden : ∀ i, 1 / 2 ≤ ‖1 + (d i : ℂ) * pC N v h‖ := by
    intro i
    have h1 : ‖(d i : ℂ) * pC N v h‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |d i| * ‖pC N v h‖ ≤ T * (T * (2 / |h|)) :=
            mul_le_mul (hd i) hm (norm_nonneg _) hT0.le
        _ = 2 * T ^ 2 / |h| := by ring
        _ ≤ 1 / 2 := by rw [div_le_iff₀ hh0]; linarith
    have h2 := norm_sub_norm_le (1 : ℂ) (-((d i : ℂ) * pC N v h))
    rw [sub_neg_eq_add, norm_neg, norm_one] at h2
    linarith
  have hβ : ‖cBeta N d (pC N v h)‖ ≤ 4 * T ^ 2 := by
    refine (norm_average_le hN _ (C := 4 * T ^ 2) fun i => ?_).trans
      (le_of_eq (by rw [hκ, div_self hN.ne', one_mul]))
    rw [norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have h1 := pow_le_pow_left₀ (by norm_num) (hden i) 2
    rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) h1)]
    have h2 := pow_le_pow_left₀ (abs_nonneg _) (hd i) 2
    nlinarith [sq_nonneg T]
  have h1 := congrArg norm hcrit
  rw [norm_mul, norm_one] at h1
  have h2 : (1 : ℝ) ≤ 4 * T ^ 2 * (T * (4 / |h| ^ 2)) := by
    rw [← h1]; exact mul_le_mul hβ hα (norm_nonneg _) (by positivity)
  have h3 : 4 * T ^ 2 * (T * (4 / |h| ^ 2)) = 16 * T ^ 3 / |h| ^ 2 := by ring
  rw [h3, le_div_iff₀ (by positivity), one_mul] at h2
  have h4 : (4 * T ^ 2) ^ 2 < |h| ^ 2 := pow_lt_pow_left₀ hcon (by positivity) two_ne_zero
  have h5 : T ^ 3 ≤ T ^ 4 := pow_le_pow_right₀ hT (by norm_num)
  nlinarith

/-- The difference of the scalar trace maps is at most `2*y*‖h - h0‖/τ^2`
when their pole distances are at least `τ/2` and `τ`. -/
theorem pC_sub_le (hN : 0 < N) {τ : ℝ} (hτ : 0 < τ) {h h0 : ℂ}
    (hv0 : ∀ j, τ ≤ ‖(v j : ℂ) - h0‖) (hv : ∀ j, τ / 2 ≤ ‖(v j : ℂ) - h‖) :
    ‖pC N v h - pC N v h0‖ ≤ (Fintype.card ι : ℝ) / N * (2 / τ ^ 2 * ‖h - h0‖) := by
  have e : pC N v h - pC N v h0 =
      (N : ℂ)⁻¹ * ∑ j, (h - h0) * (((v j : ℂ) - h) * ((v j : ℂ) - h0))⁻¹ := by
    rw [pC, pC, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : (v j : ℂ) - h ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hv j))
    have h2 : (v j : ℂ) - h0 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hτ (hv0 j))
    field_simp
    ring
  rw [e]
  refine norm_average_le hN _ fun j => ?_
  rw [norm_mul, norm_inv, norm_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine (inv_anti₀ (by positivity) (mul_le_mul (hv j) (hv0 j) hτ.le (norm_nonneg _))).trans
    (le_of_eq (by field_simp))

end Scalar

section Matrix
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n] [Nonempty n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ} {τ₀ τ e he : ℝ}

omit [Nonempty n] in
/-- The eigenvalues of `B` are at distance `≥ τ` from `hₑ`. -/
theorem IsRegularEdge.gap (H : IsRegularEdge B A τ e he) (hB : (cx B).IsHermitian) (j : p) :
    τ ≤ |hB.eigenvalues j - he| := by
  by_contra hc
  rw [not_le, abs_lt] at hc
  exact (H.nhd ⟨by linarith [hc.1], by linarith [hc.2]⟩).1
    ((mem_spectrum_iff_eig hB _).mpr ⟨j, rfl⟩)

omit [Nonempty n] in
/-- Near a point of `𝒟`, `z(h)` has the eigenvalue form. -/
theorem zt_eq_eig (hB : (cx B).IsHermitian) (hA : (cx A).IsHermitian) {h : ℂ}
    (hv : ∀ j, (hB.eigenvalues j : ℂ) - h ≠ 0)
    (hd : ∀ i, 1 + (hA.eigenvalues i : ℂ) * pC (Fintype.card n : ℝ) hB.eigenvalues h ≠ 0) :
    zt B A h = h + cQA (Fintype.card n : ℝ) hA.eigenvalues
      (pC (Fintype.card n : ℝ) hB.eigenvalues h) := by
  rw [zt, mtC_eq_pC hB hv, phi_eq_cQA_of_ne hA hd]

omit [Nonempty n] in
/-- At a real point of `𝒟` neither denominator vanishes. -/
theorem admD_ne (hB : (cx B).IsHermitian) (hA : (cx A).IsHermitian) {h : ℝ} (hh : h ∈ admD B A) :
    (∀ j, (hB.eigenvalues j : ℂ) - (h : ℂ) ≠ 0) ∧
      ∀ i, 1 + (hA.eigenvalues i : ℂ) * pC (Fintype.card n : ℝ) hB.eigenvalues (h : ℂ) ≠ 0 := by
  have h1 : ∀ j, (hB.eigenvalues j : ℂ) - (h : ℂ) ≠ 0 := fun j h0 =>
    hh.1 ((mem_spectrum_iff_eig hB h).mpr ⟨j, by exact_mod_cast sub_eq_zero.mp h0⟩)
  refine ⟨h1, fun i => ?_⟩
  rw [← mtC_eq_pC hB h1, (zt_ofReal hh).1]
  exact_mod_cast one_add_eig_ne hA hh.2 i

omit [Nonempty n] in
/-- The complex derivative of the edge map when both families of denominators are nonzero. -/
theorem zt_differentiableAt (hB : (cx B).IsHermitian) (hA : (cx A).IsHermitian) {h : ℂ}
    (hv : ∀ j, (hB.eigenvalues j : ℂ) - h ≠ 0)
    (hd : ∀ i, 1 + (hA.eigenvalues i : ℂ) * pC (Fintype.card n : ℝ) hB.eigenvalues h ≠ 0) :
    HasDerivAt (zt B A) (1 + -cBeta (Fintype.card n : ℝ) hA.eigenvalues
        (pC (Fintype.card n : ℝ) hB.eigenvalues h) *
      (((Fintype.card n : ℝ) : ℂ)⁻¹ * ∑ i, (((hB.eigenvalues i : ℂ) - h) ^ 2)⁻¹)) h := by
  refine (hasDerivAt_zt_eig hv hd).congr_of_eventuallyEq ?_
  have c1 : ∀ᶠ w in 𝓝 h, ∀ j, (hB.eigenvalues j : ℂ) - w ≠ 0 :=
    Filter.eventually_all.2 fun j =>
      (continuousAt_const.sub continuousAt_id).eventually_ne (hv j)
  have c2 : ∀ᶠ w in 𝓝 h, ∀ i, 1 + (hA.eigenvalues i : ℂ) *
      pC (Fintype.card n : ℝ) hB.eigenvalues w ≠ 0 :=
    Filter.eventually_all.2 fun i => (continuousAt_const.add (continuousAt_const.mul
      (EdgeBranch.pC_hasDerivAt _ _ hv).continuousAt)).eventually_ne (hd i)
  filter_upwards [c1, c2] with w h1 h2 using zt_eq_eig hB hA h1 h2

/-- Bounds on the edge parameter and the auxiliary inverse at a regular critical point. -/
theorem edge_step1 (hBs : Bᵀ = B) (hAs : Aᵀ = A) (hτ0 : 0 < τ₀) (hτ01 : τ₀ ≤ 1) (hτ : 0 < τ)
    (hτ1 : τ ≤ 1) (hnA : ‖A‖ ≤ τ₀⁻¹) (hnB : ‖B‖ ≤ τ₀⁻¹)
    (hy : (Fintype.card p : ℝ) / Fintype.card n ≤ τ₀⁻¹) (H : IsRegularEdge B A τ e he) :
    |he| ≤ 4 * τ₀⁻¹ ^ 2 ∧ ‖(1 + mtilde n B he • A)⁻¹‖ ≤ edgeL τ₀ τ := by
  have hB : (cx B).IsHermitian := real_symmetric_matrix_hermitian B hBs
  have hA : (cx A).IsHermitian := real_symmetric_matrix_hermitian A hAs
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hmem : he ∈ admD B A := H.nhd ⟨by linarith, by linarith⟩
  obtain ⟨hv, hd⟩ := admD_ne hB hA hmem
  have hder := zt_differentiableAt hB hA hv hd
  have hreal : ∀ᶠ s : ℝ in 𝓝 he, zt B A (s : ℂ) = (xtilde B A s : ℂ) := by
    filter_upwards [Ioo_mem_nhds (show he - τ < he by linarith) (show he < he + τ by linarith)]
      with s hs using (zt_ofReal (H.nhd hs)).2
  have h0 := (deriv_ofReal_of_real hder.differentiableAt hreal).2
  rw [H.crit, hder.deriv, Complex.ofReal_zero] at h0
  have h1 : |he| ≤ 4 * τ₀⁻¹ ^ 2 := by
    refine crit_bound hN rfl ((one_le_inv₀ hτ0).mpr hτ01) (v := hB.eigenvalues)
      (d := hA.eigenvalues) (fun j => ?_) (fun i => ?_) hy (by linear_combination -h0)
    · have := HermitianEigenvalueBound.herm_eig_le_norm _ hB j
      rw [norm_cx] at this; exact this.trans hnB
    · have := HermitianEigenvalueBound.herm_eig_le_norm _ hA i
      rw [norm_cx] at this; exact this.trans hnA
  refine ⟨h1, (interval_in_D hBs hAs hτ hτ1 H.nhd).2.trans ?_⟩
  unfold edgeL
  gcongr

/-- Local invertibility, inverse norm bounds, and differentiability of the edge map. -/
theorem edge_step2 (hBs : Bᵀ = B) (hAs : Aᵀ = A) (hτ0 : 0 < τ₀) (hτ01 : τ₀ ≤ 1) (hτ : 0 < τ)
    (hτ1 : τ ≤ 1) (hnA : ‖A‖ ≤ τ₀⁻¹)
    (hy : (Fintype.card p : ℝ) / Fintype.card n ≤ τ₀⁻¹) (H : IsRegularEdge B A τ e he)
    (hhe : |he| ≤ 4 * τ₀⁻¹ ^ 2) (hL : ‖(1 + mtilde n B he • A)⁻¹‖ ≤ edgeL τ₀ τ) {h : ℂ}
    (hh : h ∈ ball (he : ℂ) (edgeR1 τ₀ τ)) :
    IsUnit (cx B - h • (1 : Matrix p p ℂ)) ∧ ‖Mof B h 0‖ ≤ 2 / τ ∧
      ‖Rof A (mtC n B h)‖ ≤ 2 * edgeL τ₀ τ ∧ DifferentiableAt ℂ (zt B A) h ∧
      ‖zt B A h‖ ≤ edgeK0 τ₀ τ := by
  have hB : (cx B).IsHermitian := real_symmetric_matrix_hermitian B hBs
  have hA : (cx A).IsHermitian := real_symmetric_matrix_hermitian A hAs
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hmem : he ∈ admD B A := H.nhd ⟨by linarith, by linarith⟩
  have hLp := edgeL_pos hτ0 hτ
  set L := edgeL τ₀ τ with hLdef
  have hr : ‖h - he‖ < edgeR1 τ₀ τ := mem_ball_iff_norm.1 hh
  have hr1 : ‖h - he‖ ≤ τ / 2 := hr.le.trans (min_le_left _ _)
  have hr2 : ‖h - he‖ ≤ τ₀ ^ 2 * τ ^ 2 / (8 * L) := hr.le.trans (min_le_right _ _)
  have g0 : ∀ j, τ ≤ ‖(hB.eigenvalues j : ℂ) - (he : ℂ)‖ := fun j => by
    rw [← Complex.ofReal_sub, Complex.norm_real]; exact H.gap hB j
  have g1 : ∀ j, τ / 2 ≤ ‖(hB.eigenvalues j : ℂ) - h‖ := fun j => by
    have := norm_sub_norm_le ((hB.eigenvalues j : ℂ) - (he : ℂ)) (h - he)
    rw [sub_sub_sub_cancel_right] at this
    linarith [g0 j]
  have hv : ∀ j, (hB.eigenvalues j : ℂ) - h ≠ 0 := fun j =>
    norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (g1 j))
  obtain ⟨hv0, hd0⟩ := admD_ne hB hA hmem
  -- the lower bound `1/L` at `hₑ`
  have hu : IsUnit (1 + mtilde n B he • A) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hmem.2)
  have hL' : ‖Rof A (mtilde n B he : ℂ)‖ ≤ L := by
    rw [Rof, ← cx_one_add_real_smul, ← cx_inv hu, norm_cx]; exact hL
  have huc : IsUnit (1 + (mtilde n B he : ℂ) • cx A) := by
    rw [← cx_one_add_real_smul]; exact (isUnit_cx_iff_real _).mpr hu
  have k0 : ∀ i, 1 / L ≤ ‖1 + (hA.eigenvalues i : ℂ) *
      pC (Fintype.card n : ℝ) hB.eigenvalues (he : ℂ)‖ := fun i => by
    rw [← mtC_eq_pC hB hv0, (zt_ofReal hmem).1, div_le_iff₀ hLp]
    exact (one_le_eig_mul_Rof hA huc i).trans (mul_le_mul_of_nonneg_left hL' (norm_nonneg _))
  have hai : ∀ i, |hA.eigenvalues i| ≤ τ₀⁻¹ := fun i => by
    have := HermitianEigenvalueBound.herm_eig_le_norm _ hA i
    rw [norm_cx] at this; exact this.trans hnA
  have hm := pC_sub_le (v := hB.eigenvalues) hN hτ g0 g1
  have k1 : ∀ i, 1 / (2 * L) ≤ ‖1 + (hA.eigenvalues i : ℂ) *
      pC (Fintype.card n : ℝ) hB.eigenvalues h‖ := fun i => by
    set m := pC (Fintype.card n : ℝ) hB.eigenvalues h
    set m0 := pC (Fintype.card n : ℝ) hB.eigenvalues (he : ℂ)
    have h1 : ‖(hA.eigenvalues i : ℂ) * (m - m0)‖ ≤ 1 / (2 * L) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |hA.eigenvalues i| * ‖m - m0‖
          ≤ τ₀⁻¹ * (τ₀⁻¹ * (2 / τ ^ 2 * (τ₀ ^ 2 * τ ^ 2 / (8 * L)))) := by
            refine mul_le_mul (hai i) (hm.trans ?_) (norm_nonneg _) (by positivity)
            exact mul_le_mul hy (mul_le_mul_of_nonneg_left hr2 (by positivity)) (by positivity)
              (by positivity)
        _ = 1 / (4 * L) := by field_simp; norm_num
        _ ≤ 1 / (2 * L) := by gcongr; norm_num
    have h2 := norm_sub_norm_le (1 + (hA.eigenvalues i : ℂ) * m0)
      (-((hA.eigenvalues i : ℂ) * (m - m0)))
    rw [sub_neg_eq_add, norm_neg, show 1 + (hA.eigenvalues i : ℂ) * m0 +
      (hA.eigenvalues i : ℂ) * (m - m0) = 1 + (hA.eigenvalues i : ℂ) * m by ring] at h2
    have h3 := k0 i
    have h4 : 1 / L = 1 / (2 * L) + 1 / (2 * L) := by field_simp; norm_num
    linarith
  have hd : ∀ i, 1 + (hA.eigenvalues i : ℂ) *
      pC (Fintype.card n : ℝ) hB.eigenvalues h ≠ 0 := fun i =>
    norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (k1 i))
  obtain ⟨c1, c2⟩ := norm_Mof_zero_le hB (by positivity) g1
  have hL1 : 1 ≤ 2 * L := by
    have hT : 1 ≤ τ₀⁻¹ := (one_le_inv₀ hτ0).mpr hτ01
    have h1 : 1 ≤ (τ₀⁻¹ + 4 * τ₀⁻¹ ^ 2 + 1) ^ 2 := one_le_pow₀ (by nlinarith)
    have h2 : τ ^ 2 ≤ 1 := pow_le_one₀ hτ.le hτ1
    have h3 : 1 ≤ L := by
      rw [hLdef, edgeL, le_div_iff₀ (by positivity)]; linarith
    linarith
  have c3 : ‖Rof A (mtC n B h)‖ ≤ 2 * L := by
    rw [mtC_eq_pC hB hv]
    have := norm_Rof_le_of_eig hA (g := 1 / (2 * L)) (by positivity)
      ((div_le_one (by positivity)).mpr hL1) k1
    rwa [one_div, inv_inv] at this
  refine ⟨c1, by rwa [inv_div] at c2, c3, (zt_differentiableAt hB hA hv hd).differentiableAt, ?_⟩
  have h1 : ‖h‖ ≤ 4 * τ₀⁻¹ ^ 2 + 1 := by
    have := norm_le_norm_add_norm_sub' h (he : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at this
    linarith
  have h2 : ‖phi A (mtC n B h)‖ ≤ τ₀⁻¹ * (2 * L) := by
    refine (norm_phi_le _).trans (mul_le_mul ?_ c3 (norm_nonneg _) (by positivity))
    rw [norm_cx]; exact hnA
  calc ‖zt B A h‖ ≤ ‖h‖ + ‖phi A (mtC n B h)‖ := norm_add_le _ _
    _ ≤ (4 * τ₀⁻¹ ^ 2 + 1) + τ₀⁻¹ * (2 * L) := add_le_add h1 h2
    _ = edgeK0 τ₀ τ := by rw [edgeK0]; ring

omit [Nonempty n] in
/-- `m̃(h̄) = conj m̃(h)` and `z(h̄) = conj z(h)`. -/
theorem zt_conj (hBs : Bᵀ = B) (hAs : Aᵀ = A) (h : ℂ) :
    mtC n B (conj h) = conj (mtC n B h) ∧ zt B A (conj h) = conj (zt B A h) := by
  have hB : (cx B)ᴴ = cx B := real_symmetric_matrix_hermitian B hBs
  have hA : (cx A)ᴴ = cx A := real_symmetric_matrix_hermitian A hAs
  have hnn : ∀ (k : Type _) [Fintype k], conj (ninv k) = ninv k := fun k _ => by simp [ninv]
  have e1 : mtC n B (conj h) = conj (mtC n B h) := by
    have : Mof B (conj h) 0 = (Mof B h 0)ᴴ := by
      rw [edge_Mof_zero_eq, edge_Mof_zero_eq, Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_sub, hB,
        Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
      rfl
    rw [mtC, mtC, this, Matrix.trace_conjTranspose, map_mul, hnn]
    rfl
  refine ⟨e1, ?_⟩
  have e2 : ∀ u : ℂ, phi A (conj u) = conj (phi A u) := fun u => by
    have : Rof A (conj u) = (Rof A u)ᴴ := by
      rw [Rof, Rof, Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_add,
        Matrix.conjTranspose_smul, hA, Matrix.conjTranspose_one]
      rfl
    rw [phi, phi, this, Matrix.trace_mul_comm]
    nth_rewrite 1 [← hA]
    rw [← Matrix.conjTranspose_mul, Matrix.trace_conjTranspose, map_mul, hnn]
    rfl
  rw [zt, zt, e1, e2, map_add]

omit [Nonempty n] in
/-- `z(hₑ) = e`, `z'(hₑ) = 0`, `z''(hₑ) = x''(hₑ)`. -/
theorem edge_derivs (hBs : Bᵀ = B) (hAs : Aᵀ = A) (hτ : 0 < τ) (H : IsRegularEdge B A τ e he)
    {r : ℝ} (hr : 0 < r) (hdiff : DifferentiableOn ℂ (zt B A) (ball (he : ℂ) r)) :
    zt B A he = e ∧ deriv (zt B A) he = 0 ∧
      deriv (deriv (zt B A)) he = ((deriv (deriv (xtilde B A)) he : ℝ) : ℂ) := by
  have hB : (cx B).IsHermitian := real_symmetric_matrix_hermitian B hBs
  have hA : (cx A).IsHermitian := real_symmetric_matrix_hermitian A hAs
  have hmem : he ∈ admD B A := H.nhd ⟨by linarith, by linarith⟩
  have hnhds : Ioo (he - τ) (he + τ) ∈ 𝓝 he := Ioo_mem_nhds (by linarith) (by linarith)
  have hreal : ∀ t ∈ Ioo (he - τ) (he + τ),
      deriv (zt B A) (t : ℂ) = ((deriv (xtilde B A) t : ℝ) : ℂ) := by
    intro t ht
    obtain ⟨hv, hd⟩ := admD_ne hB hA (H.nhd ht)
    refine (deriv_ofReal_of_real (zt_differentiableAt hB hA hv hd).differentiableAt ?_).2
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using (zt_ofReal (H.nhd hs)).2
  refine ⟨by rw [(zt_ofReal hmem).2, H.value], ?_, ?_⟩
  · rw [hreal he ⟨by linarith, by linarith⟩, H.crit, Complex.ofReal_zero]
  · refine (deriv_ofReal_of_real ?_ (Filter.mem_of_superset hnhds hreal)).2
    exact ((hdiff.deriv isOpen_ball) _ (mem_ball_self hr)).differentiableAt
      (ball_mem_nhds _ hr)

end Matrix

end AnisotropicLocalLaws
