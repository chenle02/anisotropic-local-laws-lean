import AnisotropicLocalLaws.Eigenvalues.CompressedCovariance
import AnisotropicLocalLaws.LocalLaw.Main
import AnisotropicLocalLaws.Ridge.Event

/-! # Sample norm bounds from spectral exclusion

`mp_support_le` bounds the right endpoint of the identity-weight deterministic support.
`fixed_distance_seq` excludes empirical eigenvalues a fixed distance from the support.
`norm_sq_whp` bounds the sample squared norm by `(1 + √(p/n))² + δ` with high probability.
`ridge_event` gives the corresponding norm event for a weighted matrix's negative part.
The sharp sample threshold agrees with the Ding–Yang norm bound.
-/

open MeasureTheory Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator BigOperators MatrixOrder

universe u

namespace AnisotropicLocalLaws

section MP
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n] [Nonempty n]

omit [DecidableEq n] [Nonempty n] in
theorem mp_mtilde {h : ℝ} (hh : h ≠ 0) :
    mtilde n (0 : Matrix p p ℝ) h = -((Fintype.card p : ℝ) / Fintype.card n / h) := by
  have e : ((0 : Matrix p p ℝ) - h • (1 : Matrix p p ℝ))⁻¹ = (-h⁻¹) • (1 : Matrix p p ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [zero_sub, ← neg_smul, smul_mul_smul_comm, mul_one, neg_mul_neg, mul_inv_cancel₀ hh, one_smul]
  rw [mtilde, e, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
  ring

theorem mp_phi {u : ℝ} (hu : 1 + u ≠ 0) : phiReal (1 : Matrix n n ℝ) u = (1 + u)⁻¹ := by
  have hn : (Fintype.card n : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have e : (1 + u • (1 : Matrix n n ℝ))⁻¹ = (1 + u)⁻¹ • (1 : Matrix n n ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [show (1 : Matrix n n ℝ) + u • (1 : Matrix n n ℝ) = (1 + u) • (1 : Matrix n n ℝ) by
      rw [add_smul, one_smul], smul_mul_smul_comm, mul_one, mul_inv_cancel₀ hu, one_smul]
  rw [phiReal, e, one_mul, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
  field_simp

/-- `x(h) = h + h/(h - y)` for `A = I`, `B = 0`, `h > y = p/n`. -/
theorem mp_xReal {h : ℝ} (hh : (Fintype.card p : ℝ) / Fintype.card n < h) :
    xReal (0 : Matrix p p ℝ) (1 : Matrix n n ℝ) h =
      h + h / (h - (Fintype.card p : ℝ) / Fintype.card n) := by
  set y := (Fintype.card p : ℝ) / Fintype.card n with hy
  have h0 : 0 ≤ y := by positivity
  have h1 : h ≠ 0 := by linarith
  have h2 : h - y ≠ 0 := by linarith
  have h3 : 1 + -(y / h) = (h - y) / h := by field_simp; ring
  rw [xReal, mp_mtilde h1, ← hy, mp_phi (by rw [h3]; exact div_ne_zero h2 h1), h3, inv_div]

theorem mp_domPlus {h : ℝ} (hh : (Fintype.card p : ℝ) / Fintype.card n +
    √((Fintype.card p : ℝ) / Fintype.card n) < h) :
    h ∈ DomPlus (0 : Matrix p p ℝ) (1 : Matrix n n ℝ) := by
  set y := (Fintype.card p : ℝ) / Fintype.card n with hy
  have h0 : 0 ≤ y := by positivity
  have hs := Real.sqrt_nonneg y
  have hyh : y < h := by linarith
  have h1 : h ≠ 0 := by linarith
  have h2 : 0 < h - y := by linarith
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one, sub_zero]
    exact isUnit_one.smul (Units.mk0 h h1)
  · have e : (1 : Matrix n n ℝ) + mtilde n (0 : Matrix p p ℝ) h • (1 : Matrix n n ℝ) =
        ((h - y) / h) • (1 : Matrix n n ℝ) := by
      rw [mp_mtilde h1, ← hy, show (h - y) / h = 1 + -(y / h) by field_simp; ring, add_smul,
        one_smul]
    rw [e, Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ (div_ne_zero h2.ne' h1)
  · have e : xReal (0 : Matrix p p ℝ) (1 : Matrix n n ℝ) =ᶠ[𝓝 h] fun t => t + t / (t - y) := by
      filter_upwards [Ioi_mem_nhds hyh] with t ht using mp_xReal ht
    have hd : HasDerivAt (fun t : ℝ => t + t / (t - y))
        (1 + (1 * (h - y) - h * 1) / (h - y) ^ 2) h :=
      (hasDerivAt_id h).add ((hasDerivAt_id h).div ((hasDerivAt_id h).sub_const y) h2.ne')
    rw [e.deriv_eq, hd.deriv]
    have h3 : y < (h - y) ^ 2 := by
      calc y = √y ^ 2 := (Real.sq_sqrt h0).symm
        _ < (h - y) ^ 2 := pow_lt_pow_left₀ (by linarith) hs two_ne_zero
    have h4 : 1 + (1 * (h - y) - h * 1) / (h - y) ^ 2 = ((h - y) ^ 2 - y) / (h - y) ^ 2 := by
      field_simp; ring
    rw [h4]
    exact div_pos (by linarith) (by positivity)

/-- **The right edge of the Marchenko-Pastur law**: for `A = I`, `B = 0`, every point of `supp F` is
at most `(1 + √(p/n))²`. -/
theorem mp_support_le [Nonempty p] {E : ℝ}
    (hE : E ∈ (detLaw (0 : Matrix p p ℝ) (1 : Matrix n n ℝ)).support) :
    E ≤ (1 + √((Fintype.card p : ℝ) / Fintype.card n)) ^ 2 := by
  by_contra hc
  rw [not_le] at hc
  set y := (Fintype.card p : ℝ) / Fintype.card n with hy
  have hc0 : (0 : ℝ) < Fintype.card p := by exact_mod_cast Fintype.card_pos
  have hn0 : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have h0 : 0 < y := div_pos hc0 hn0
  have hs := Real.sqrt_pos.mpr h0
  have hq : √y ^ 2 = y := Real.sq_sqrt h0.le
  have hle : y + √y ≤ E := by nlinarith
  have hcont : ContinuousOn (fun t : ℝ => t + t / (t - y)) (Icc (y + √y) E) :=
    continuousOn_id.add (continuousOn_id.div (continuousOn_id.sub continuousOn_const)
      fun t ht => by have := ht.1; show t - y ≠ 0; linarith)
  have hl : (y + √y) + (y + √y) / (y + √y - y) = (1 + √y) ^ 2 := by
    rw [add_sub_cancel_left]
    field_simp
    nlinarith
  have hr : E ≤ E + E / (E - y) := by
    have : 0 ≤ E / (E - y) := div_nonneg (by linarith) (by linarith)
    linarith
  obtain ⟨t, ht, hte⟩ := intermediate_value_Icc hle hcont ⟨hl.trans_le hc.le, hr⟩
  have h1 : y + √y < t := by
    refine lt_of_le_of_ne ht.1 fun h => ?_
    rw [← h] at hte
    exact absurd (hl.symm.trans hte) hc.ne
  refine xReal_notMem_support Matrix.transpose_zero Matrix.transpose_one (mp_domPlus h1) ?_
  rw [mp_xReal (by linarith)]
  simp only at hte
  rwa [hte]

omit [DecidableEq n] [Nonempty n] in
/-- `‖Z‖² ≤ c` if every eigenvalue of `ZᵀZ` is at most `c`. -/
theorem norm_sq_le_of_spec {Z : Matrix n p ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x ∈ spectrum ℝ (Zᵀ * Z), x ≤ c) : ‖cx Z‖ ^ 2 ≤ c := by
  have hP : (Zᵀ * Z).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_conjTranspose_mul_self Z
  have e : (cx Z)ᴴ * cx Z = cx (Zᵀ * Z) := by
    rw [cx_mul]; congr 1; ext i j; simp [Matrix.conjTranspose_apply]
  rw [pow_two, ← Matrix.l2_opNorm_conjTranspose_mul_self, e, norm_cx]
  refine EigenvalueNorm.norm_le_of_eigenvalues _ hP.isHermitian hc fun j => ?_
  rw [abs_of_nonneg (hP.eigenvalues_nonneg j)]
  exact h _ (hP.isHermitian.eigenvalues_mem_spectrum_real j)

end MP

section Prob
variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χ : ℕ → ℝ} {τ₀ C4 cχ τ τ' : ℝ}

/-- Under the standing assumptions, with high probability every eigenvalue of
`ZᵀAZ + B` is within τ' of the deterministic support, for `0 < τ' < 1`. -/
theorem fixed_distance_seq (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (h' : 0 < τ') (h1' : τ' < 1) :
    WHP μ fun n => {ω | ∀ x ∈ spectrum ℝ ((Z n ω)ᵀ * A n * Z n ω + B n),
      Metric.infDist x (detLaw (B n) (A n)).support < τ'} := by
  have h0 := H.tau_pos
  have h01 := H.tau_lt.le
  have hc := H.c4.c_pos
  have hT : 1 ≤ τ₀⁻¹ := (one_le_inv₀ h0).mpr h01
  set K := τ₀⁻¹ + τ₀⁻¹ * (covCZ τ₀ + 1) ^ 2 with hK
  have hK1 : 1 ≤ K := by
    have : 0 ≤ τ₀⁻¹ * (covCZ τ₀ + 1) ^ 2 := by positivity
    linarith
  have t0 : 0 < K⁻¹ := inv_pos.mpr (by linarith)
  have t1 : K⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hK1
  have hε : 0 < cχ / 4 := by linarith
  have hε2 : cχ / 4 < cχ / 2 := by linarith
  have key := comparison_general_ext (τA := 1) (Atoms := fun _ => ∅) (ε := K⁻¹ / 16) H
    (SuppEv.of_trunc H.c1 H.c4 H.C4_pos.le hε hε2) (by linarith) (by linarith) h' h1'
    (greenComparison (H.ext_modelDet (by linarith) (by linarith) h' h1')
      (ThetaExt.eta_ge (by linarith)) (H.bddLaw_ext (by linarith) (by linarith) h' h1'))
  refine fixed_distance (F := fun n => detLaw (B n) (A n)) (Cm := max 1 (2 * √(16 * C4))) Z
    (truncZ μ Z χ (cχ / 4)) h0 h01 t0 t1 h' h1'.le (zero_le_one.trans (le_max_left _ _))
    (covCZ_nonneg τ₀) (by rw [inv_inv]) H.symm_B H.symm_A H.norm_A H.norm_B H.aspect
    (fun _ => inferInstance) (fun n hn z hz => ?_) (trunc_close H.c1 H.c4 hε hε2 H.aspect)
    (trunc_norm H.c1 H.c4 hε hε2 (inv_nonneg.mpr h0.le) (by unfold covCZ; linarith) H.aspect) ?_
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hpp : 0 < p n := by exact_mod_cast (mul_pos h0 hn').trans_le (H.aspect_low n)
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have : Nonempty (Fin (p n)) := ⟨⟨0, hpp⟩⟩
    have h := mdet_eq_detLaw (H.symm_B n) (H.symm_A n) hz
    rwa [Fintype.card_fin, Fintype.card_fin] at h
  · have hi : K⁻¹⁻¹ ≤ (K⁻¹ / 16)⁻¹ := inv_anti₀ (by linarith) (by linarith)
    intro ε hε D hD
    filter_upwards [key ε hε D hD] with n hn w
    obtain ⟨z, hz⟩ := w
    refine hn ⟨z, hz.1, ⟨outEps_im_pos hz, hz.2.1.trans hi, hz.2.2.2.1, hz.2.2.2.2.trans hi,
      fun a ha => absurd ha (Set.notMem_empty a)⟩, fun x hx => ?_⟩
    rw [← Real.dist_eq]
    exact hz.2.2.1.trans (Metric.infDist_le_dist_of_mem hx)

omit [∀ n, IsProbabilityMeasure (μ n)] in
/-- Replacing the deterministic matrices by `A = I` and `B = 0`
preserves the model sequence assumptions. -/
theorem ModelSeq.gram (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) :
    ModelSeq μ p (fun _ => 0) (fun _ => 1) Z χ τ₀ C4 cχ := by
  have hT : 1 ≤ τ₀⁻¹ := (one_le_inv₀ H.tau_pos).mpr H.tau_lt.le
  have e1 : ∀ n : ℕ, cx (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := fun n =>
    Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one
  have e0 : ∀ n : ℕ, cx (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := fun n =>
    Matrix.map_zero _ Complex.ofReal_zero
  refine ⟨H.tau_pos, H.tau_lt, H.C4_pos, fun _ => Matrix.transpose_zero,
    fun _ => Matrix.transpose_one, H.c1, fun n hn => ?_, fun n => ?_, fun n => ?_, H.aspect_low,
    H.aspect, H.c4⟩
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [e1, norm_one]; exact H.tau_lt.le
  · rw [e1]; exact matrix_identity_norm_le_one.trans hT
  · rw [e0, norm_zero]; linarith

/-- Under the standing assumptions, for every fixed positive δ,
`‖Z‖² ≤ (1 + √(p/n))² + δ` with high probability. -/
theorem norm_sq_whp (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) {δ : ℝ} (hδ : 0 < δ) :
    WHP μ fun n => {ω | ‖cx (Z n ω)‖ ^ 2 ≤ (1 + √((p n : ℝ) / n)) ^ 2 + δ} := by
  have hm : 0 < min δ (1 / 2) := lt_min hδ (by norm_num)
  intro D hD
  filter_upwards [fixed_distance_seq H.gram hm ((min_le_right _ _).trans_lt (by norm_num)) D hD,
    eventually_ge_atTop 1] with n h hn
  refine (measureReal_mono (compl_subset_compl.mpr ?_)).trans h
  intro ω hω
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpp : 0 < p n := by exact_mod_cast (mul_pos H.tau_pos hn').trans_le (H.aspect_low n)
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Fin (p n)) := ⟨⟨0, hpp⟩⟩
  refine norm_sq_le_of_spec (by positivity) fun x hx => ?_
  have h1 := hω x (by rwa [Matrix.mul_one, add_zero])
  obtain ⟨t, ht, htx⟩ := (Metric.infDist_lt_iff
    (Measure.nonempty_support (IsProbabilityMeasure.ne_zero _))).mp h1
  have h2 := mp_support_le ht
  rw [Fintype.card_fin, Fintype.card_fin] at h2
  rw [Real.dist_eq] at htx
  linarith [(abs_lt.mp htx).2, min_le_left δ (1 / 2)]

/-- Under the standing assumptions, the norm condition
`‖A₋‖ ‖Z‖² ≤ ‖A₋‖ (1 + √(p/n))² + τ` holds with high probability for positive τ. -/
theorem ridge_event (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hτ : 0 < τ) :
    WHP μ fun n => {ω | RidgeNorm (A n) ((p n : ℝ) / n) τ (Z n ω)} := by
  have h0 := H.tau_pos
  intro D hD
  filter_upwards [norm_sq_whp H (mul_pos hτ h0) D hD] with n h
  refine (measureReal_mono (compl_subset_compl.mpr ?_)).trans h
  intro ω hω
  have hω' : ‖cx (Z n ω)‖ ^ 2 ≤ (1 + √((p n : ℝ) / n)) ^ 2 + τ * τ₀ := hω
  have hN := (norm_negPart_le (H.symm_A n)).trans (H.norm_A n)
  change ‖cx (A n)⁻‖ * ‖cx (Z n ω)‖ ^ 2 ≤ ‖cx (A n)⁻‖ * (1 + √((p n : ℝ) / n)) ^ 2 + τ
  calc _ ≤ ‖cx (A n)⁻‖ * ((1 + √((p n : ℝ) / n)) ^ 2 + τ * τ₀) := by gcongr
    _ = ‖cx (A n)⁻‖ * (1 + √((p n : ℝ) / n)) ^ 2 + ‖cx (A n)⁻‖ * (τ * τ₀) := by ring
    _ ≤ ‖cx (A n)⁻‖ * (1 + √((p n : ℝ) / n)) ^ 2 + τ₀⁻¹ * (τ * τ₀) := by gcongr
    _ = _ := by field_simp

end Prob

end AnisotropicLocalLaws
