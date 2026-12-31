import AnisotropicLocalLaws.Component.BulkBounds
import AnisotropicLocalLaws.Eigenvalues.OutsideLocation
import AnisotropicLocalLaws.LinearStatistics.Atoms

/-! # Support bounds and control near deterministic atoms

`lss_support_bound` bounds the deterministic support by 10τ₀⁻².
`lss_im_mdet_le` bounds Im m on the full domain under edge and bulk regularity.
`lss_sep` separates positive-mass atoms from interval endpoints and components.
`lss_F_near_atoms` shows that sufficiently small atom neighborhoods carry only atom mass.
-/

open MeasureTheory Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator BigOperators
open AnisotropicLocalLaws.StieltjesTransform (stieltjes)

namespace AnisotropicLocalLaws

/-! ### The support is bounded -/

/-- `C₀ = 10τ₀⁻²`. -/
noncomputable def lssC0 (τ₀ : ℝ) : ℝ := 10 * τ₀⁻¹ ^ 2

theorem lss_inv_one_add {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Matrix ι ι ℂ}
    (h : ‖X‖ ≤ 1 / 2) : IsUnit (1 + X) ∧ ‖(1 + X)⁻¹‖ ≤ 2 := by
  have h1 := ScalarNetSpectrum.inv_one_add_norm_le X 1 (by simpa using h)
  rw [one_smul] at h1
  exact h1

theorem lss_norm_ninv_trace {ι : Type*} [Fintype ι] [DecidableEq ι] (n : Type*) [Fintype n]
    (X : Matrix ι ι ℂ) :
    ‖ninv n * Matrix.trace X‖ ≤ (Fintype.card ι : ℝ) / Fintype.card n * ‖X‖ := by
  rw [norm_mul, ninv, norm_inv, Complex.norm_natCast, div_mul_eq_mul_div, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (norm_trace_le _) (by positivity)

section Matrix
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ} {τ₀ : ℝ}

/-- For `|h| ≥ 8τ₀⁻²`: `h ∈ 𝒟₊` and `|x(h) - h| ≤ 2τ₀⁻¹`. -/
theorem lss_far_domPlus [Nonempty p] [Nonempty n] (hB : Bᵀ = B) (hA : Aᵀ = A) (h0 : 0 < τ₀)
    (h01 : τ₀ ≤ 1) (hnA : ‖cx A‖ ≤ τ₀⁻¹) (hnB : ‖cx B‖ ≤ τ₀⁻¹)
    (hy : (Fintype.card p : ℝ) / Fintype.card n ≤ τ₀⁻¹) {h : ℝ} (hh : 8 * τ₀⁻¹ ^ 2 ≤ |h|) :
    h ∈ DomPlus B A ∧ |xReal B A h - h| ≤ 2 * τ₀⁻¹ := by
  set T := τ₀⁻¹ with hT
  have hT1 : 1 ≤ T := (one_le_inv₀ h0).mpr h01
  have hT0 : 0 < T := by linarith
  have hh0 : 0 < |h| := by nlinarith
  have hne : (h : ℂ) ≠ 0 := by exact_mod_cast abs_pos.mp hh0
  have hnh : ‖(h : ℂ)⁻¹‖ = |h|⁻¹ := by rw [norm_inv, Complex.norm_real, Real.norm_eq_abs]
  -- the resolvent of `B`
  have hX : ‖-(h : ℂ)⁻¹ • cx B‖ ≤ 1 / 2 := by
    rw [norm_smul, norm_neg, hnh, inv_mul_eq_div, div_le_iff₀ hh0]
    nlinarith
  obtain ⟨b1, b2⟩ := lss_inv_one_add hX
  have eB : cx B + (0 - (h : ℂ)) • (1 : Matrix p p ℂ) =
      (-(h : ℂ)) • (1 + -(h : ℂ)⁻¹ • cx B) := by
    rw [smul_add, smul_smul, neg_mul_neg, mul_inv_cancel₀ hne, one_smul, zero_sub, add_comm]
  have uB : IsUnit (cx B + (0 - (h : ℂ)) • (1 : Matrix p p ℂ)) := by
    rw [eB]; exact b1.smul (Units.mk0 (-(h : ℂ)) (neg_ne_zero.mpr hne))
  have nM : ‖Mof B (h : ℂ) 0‖ ≤ 1 / (4 * T ^ 2) := by
    have e : Mof B (h : ℂ) 0 = (-(h : ℂ))⁻¹ • (1 + -(h : ℂ)⁻¹ • cx B)⁻¹ := by
      rw [Mof, eB]
      refine Matrix.inv_eq_right_inv ?_
      rw [smul_mul_smul_comm, mul_inv_cancel₀ (neg_ne_zero.mpr hne), one_smul,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp b1)]
    rw [e, norm_smul, norm_inv, norm_neg, Complex.norm_real, Real.norm_eq_abs, inv_mul_eq_div]
    refine (div_le_div₀ zero_le_two b2 (by positivity) hh).trans (le_of_eq ?_)
    field_simp; norm_num
  set u := extMtC n B (h : ℂ) with hu
  have nu : ‖u‖ ≤ 1 / (4 * T) := by
    refine (lss_norm_ninv_trace n _).trans ((mul_le_mul hy nM (norm_nonneg _) hT0.le).trans
      (le_of_eq ?_))
    field_simp
  have nuA : ‖u • cx A‖ ≤ 1 / 2 := by
    rw [norm_smul]
    refine (mul_le_mul nu hnA (norm_nonneg _) (by positivity)).trans ?_
    rw [show 1 / (4 * T) * T = 1 / 4 by field_simp]; norm_num
  obtain ⟨a1, a2⟩ := lss_inv_one_add nuA
  have nAR : ‖cx A * Rof A u‖ ≤ 2 * T := by
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    rw [mul_comm 2 T]
    exact mul_le_mul hnA a2 (norm_nonneg _) hT0.le
  have hadm : h ∈ admD B A := mem_admD_iff.mpr ⟨uB, a1⟩
  have hcn : (Fintype.card n : ℝ) / Fintype.card n = 1 :=
    div_self (by exact_mod_cast Fintype.card_ne_zero)
  constructor
  · refine ⟨hadm, ?_⟩
    obtain ⟨s, hs, -⟩ := extZC_hasDerivAt hB hA hadm
    rw [(xReal_hasDerivAt hs).deriv]
    have hd := (hasDerivAt_id (h : ℂ)).add ((phi_hasDerivAt A a1).comp (h : ℂ)
      (extMtC_hasDerivAt (n := n) B uB))
    have e := hs.unique hd
    set P := ninv n * Matrix.trace (cx A * Rof A u * (cx A * Rof A u)) with hP
    set Q := ninv n * Matrix.trace (Mof B (h : ℂ) 0 * Mof B (h : ℂ) 0) with hQ
    have nP : ‖P‖ ≤ 2 * T * (2 * T) := by
      refine (lss_norm_ninv_trace n _).trans ?_
      rw [hcn, one_mul]
      exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul nAR nAR (norm_nonneg _) (by positivity))
    have nQ : ‖Q‖ ≤ T * (1 / (4 * T ^ 2) * (1 / (4 * T ^ 2))) :=
      (lss_norm_ninv_trace n _).trans (mul_le_mul hy ((Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul nM nM (norm_nonneg _) (by positivity))) (norm_nonneg _) hT0.le)
    have nPQ : ‖P * Q‖ ≤ 1 / 4 := by
      rw [norm_mul]
      refine (mul_le_mul nP nQ (norm_nonneg _) (by positivity)).trans ?_
      rw [show 2 * T * (2 * T) * (T * (1 / (4 * T ^ 2) * (1 / (4 * T ^ 2)))) = 1 / 4 * T⁻¹ by
        field_simp; norm_num]
      have := inv_le_one_of_one_le₀ hT1
      linarith
    have e2 : P * Q = ((1 - s : ℝ) : ℂ) := by
      push_cast; rw [e]; ring
    rw [e2, Complex.norm_real, Real.norm_eq_abs] at nPQ
    linarith [(abs_le.mp nPQ).2]
  · have e : ((xReal B A h - h : ℝ) : ℂ) = phi A u := by
      push_cast; rw [← extZC_ofReal, extZC, add_sub_cancel_left]
    rw [← Real.norm_eq_abs, ← Complex.norm_real, e]
    refine (lss_norm_ninv_trace n _).trans ?_
    rwa [hcn, one_mul]

/-- Under matrix norm and aspect ratio bounds, the support lies in `[-10τ₀⁻², 10τ₀⁻²]`. -/
theorem lss_support_bound [Nonempty p] [Nonempty n] (hB : Bᵀ = B) (hA : Aᵀ = A) (h0 : 0 < τ₀)
    (h01 : τ₀ ≤ 1) (hnA : ‖cx A‖ ≤ τ₀⁻¹) (hnB : ‖cx B‖ ≤ τ₀⁻¹)
    (hy : (Fintype.card p : ℝ) / Fintype.card n ≤ τ₀⁻¹) {x : ℝ}
    (hx : x ∈ (detLaw B A).support) : |x| ≤ lssC0 τ₀ := by
  have hT1 : 1 ≤ τ₀⁻¹ := (one_le_inv₀ h0).mpr h01
  have far := fun {h : ℝ} (hh : 8 * τ₀⁻¹ ^ 2 ≤ |h|) => lss_far_domPlus hB hA h0 h01 hnA hnB hy hh
  by_contra hc
  rw [not_le, lssC0] at hc
  have key : ∀ a b : ℝ, a ≤ b → (∀ h ∈ Icc a b, 8 * τ₀⁻¹ ^ 2 ≤ |h|) →
      x ∈ Icc (xReal B A a) (xReal B A b) → False := by
    intro a b hab hfar hxm
    have hcont : ContinuousOn (xReal B A) (Icc a b) := fun h hh =>
      (differentiableAt_of_deriv_ne_zero
        (far (hfar h hh)).1.2.ne').continuousAt.continuousWithinAt
    obtain ⟨h, hh, rfl⟩ := intermediate_value_Icc hab hcont hxm
    exact xReal_notMem_support hB hA (far (hfar h hh)).1 hx
  have hsq : τ₀⁻¹ ≤ τ₀⁻¹ ^ 2 := by nlinarith
  have hS0 : 0 < 8 * τ₀⁻¹ ^ 2 := by positivity
  rcases le_total 0 x with hx0 | hx0
  · rw [abs_of_nonneg hx0] at hc
    have hf : ∀ h ∈ Icc (8 * τ₀⁻¹ ^ 2) (x + 2 * τ₀⁻¹), 8 * τ₀⁻¹ ^ 2 ≤ |h| := fun h hh =>
      hh.1.trans (le_abs_self h)
    have hab : 8 * τ₀⁻¹ ^ 2 ≤ x + 2 * τ₀⁻¹ := by linarith
    have e1 := abs_le.mp (far (hf _ ⟨le_rfl, hab⟩)).2
    have e2 := abs_le.mp (far (hf _ ⟨hab, le_rfl⟩)).2
    exact key _ _ hab hf ⟨by linarith [e1.2], by linarith [e2.1]⟩
  · rw [abs_of_nonpos hx0] at hc
    have hf : ∀ h ∈ Icc (x - 2 * τ₀⁻¹) (-(8 * τ₀⁻¹ ^ 2)), 8 * τ₀⁻¹ ^ 2 ≤ |h| := fun h hh => by
      rw [abs_of_nonpos (by linarith [hh.2])]; linarith [hh.2]
    have hab : x - 2 * τ₀⁻¹ ≤ -(8 * τ₀⁻¹ ^ 2) := by linarith
    have e1 := abs_le.mp (far (hf _ ⟨le_rfl, hab⟩)).2
    have e2 := abs_le.mp (far (hf _ ⟨hab, le_rfl⟩)).2
    exact key _ _ hab hf ⟨by linarith [e1.2], by linarith [e2.1]⟩

/-- No atom at a point above which `Im m` stays bounded. -/
theorem lss_no_atom [Nonempty p] [Nonempty n] (hB : Bᵀ = B) (hA : Aᵀ = A) {γ η₁ C : ℝ}
    (h1 : 0 < η₁) (hC : ∀ η : ℝ, 0 < η → η ≤ η₁ → (mdet B A ⟨γ, η⟩).im ≤ C) :
    detLaw B A {γ} = 0 := by
  set y : ℝ := (Fintype.card p : ℝ) / Fintype.card n with hy
  have hy0 : 0 < y :=
    div_pos (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast Fintype.card_pos)
  have t1 : Tendsto (fun η : ℝ => η * (mdet B A ⟨γ, η⟩).im) (𝓝[>] 0)
      (𝓝 (y * (detLaw B A).real {γ})) := by
    have h2 := (Complex.continuous_im.tendsto _).comp (lss_tendsto_mul_stieltjes (detLaw B A) γ)
    rw [Complex.im_ofReal_mul, Complex.I_im, mul_one] at h2
    refine (h2.const_mul y).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η hη
    rw [Function.comp_apply, Complex.im_ofReal_mul, im_of_rep (mdet_rep hB hA) (z := ⟨γ, η⟩) hη]
    ring
  have t2 : Tendsto (fun η : ℝ => η * C) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun η : ℝ => η * C) (𝓝 0) (𝓝 (0 * C)) :=
      (continuous_id.mul continuous_const).tendsto 0
    rw [zero_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h3 : y * (detLaw B A).real {γ} ≤ 0 := by
    refine le_of_tendsto_of_tendsto t1 t2 ?_
    filter_upwards [Ioc_mem_nhdsGT h1] with η hη
    exact mul_le_mul_of_nonneg_left (hC η hη.1 hη.2) hη.1.le
  have h4 : (detLaw B A).real {γ} = 0 :=
    le_antisymm (by by_contra hc; exact absurd (mul_pos hy0 (not_le.mp hc)) (not_lt.mpr h3))
      measureReal_nonneg
  exact (measureReal_eq_zero_iff (by finiteness)).mp h4

end Matrix

/-! ### The bound of `Im m` -/

/-- `τ' = min{τ_𝒜, τ_*, 1/2}`: the size of the edge neighbourhoods. -/
noncomputable def lssTau (τ₀ τ τA : ℝ) : ℝ := min (tauP τ₀ τ τA) (1 / 2)

/-- The constant of `Im m ≤ C` on `Θ^all`; it depends on `τ₀, τ, τ_𝒜` and on the constants
`c_{τ,τ'}` of the bulk regularity. -/
noncomputable def lssCm (τ₀ τ τA : ℝ) (c : ℝ → ℝ) : ℝ :=
  max (edgeCup τ₀ τ * √(1 + τ⁻¹))
    (max (τ₀⁻¹ / lssTau τ₀ τ τA ^ 2 * τ⁻¹) (1 / (τ₀ * omegaB c (lssTau τ₀ τ τA))))

section Model
variable {p n : ℕ} {B : Matrix (Fin p) (Fin p) ℝ} {A : Matrix (Fin n) (Fin n) ℝ} {τ₀ τ τA : ℝ}
  {atoms : Finset ℝ} {ι : Type*} {l u : ι → ℝ} {c : ℝ → ℝ}

theorem lssTau_pos (H : RegularModel B A τ₀ τ atoms l u) (hτA : 0 < τA) : 0 < lssTau τ₀ τ τA :=
  lt_min (tauP_pos H.tau0_pos H.tau_pos hτA) (by norm_num)

theorem lssCm_nonneg (H : RegularModel B A τ₀ τ atoms l u) : 0 ≤ lssCm τ₀ τ τA c := by
  have h1 := H.tau0_pos
  have h2 := H.tau_pos
  exact le_max_of_le_right (le_max_of_le_left (by positivity))

/-- `Im m ≤ C` within `τ_*` of an edge. -/
theorem lss_im_edge (H : RegularModel B A τ₀ τ atoms l u) (e : Bool × ι) {z : ℂ}
    (hre : |z.re| ≤ τ⁻¹) (he : |z.re - endPt l u e| ≤ edgeTau τ₀ τ) (h0 : 0 < z.im)
    (h1 : z.im ≤ τ⁻¹) : (mdet B A z).im ≤ edgeCup τ₀ τ * √(1 + τ⁻¹) := by
  have : Nonempty (Fin p) := ⟨⟨0, H.pos.1⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, H.pos.2⟩⟩
  have hF : IsSpecMeasure B A (detLaw B A) := ⟨inferInstance, mdet_rep H.symm_B H.symm_A⟩
  obtain ⟨he', hd⟩ := H.edgeData e
  have hT := edgeTau_pos H.tau0_pos H.tau_pos
  have hT1 : edgeTau τ₀ τ ≤ 1 := (edgeTau_le H.tau0_pos H.tau_pos H.tau_le).trans H.tau_le
  obtain ⟨-, -, b1, b2⟩ := (regular_edge_bounds hd hF).2.1 _ hT le_rfl z ⟨hre, he, h0, h1⟩
  set q := √(|z.re - endPt l u e| + z.im) with hq
  have hq0 : 0 < q := Real.sqrt_pos.mpr (by positivity)
  have hq1 : q ≤ √(1 + τ⁻¹) := Real.sqrt_le_sqrt (by linarith)
  have hC : 0 < edgeCup τ₀ τ := by
    by_contra hc
    have hm := (mdet_spec H.symm_B H.symm_A h0).1
    by_cases hs : z.re ∈ (detLaw B A).support
    · exact absurd (hm.trans_le (b1 hs).1.2) (not_lt.mpr
        (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hc) hq0.le))
    · exact absurd (hm.trans_le (b2 hs).1.2) (not_lt.mpr
        (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hc) (by positivity)))
  by_cases hs : z.re ∈ (detLaw B A).support
  · exact (b1 hs).1.2.trans (mul_le_mul_of_nonneg_left hq1 hC.le)
  · refine (b2 hs).1.2.trans (mul_le_mul_of_nonneg_left (le_trans ?_ hq1) hC.le)
    rw [div_le_iff₀ hq0, hq, Real.mul_self_sqrt (by positivity)]
    linarith [abs_nonneg (z.re - endPt l u e)]

/-- `Im m ≤ C` in the interior of an interval component. -/
theorem lss_im_bulk (H : RegularModel B A τ₀ τ atoms l u) {k : ι}
    (hb : RegBulk B A (l k) (u k) τ c) {τ' : ℝ} (h' : 0 < τ') (h1' : τ' < 1) {z : ℂ}
    (hre : |z.re| ≤ τ⁻¹) (hk : z.re ∈ Ibulk (l k) (u k) τ') (h0 : 0 < z.im) (h1 : z.im ≤ τ⁻¹) :
    (mdet B A z).im ≤ 1 / (τ₀ * omegaB c τ') := by
  have : Nonempty (Fin p) := ⟨⟨0, H.pos.1⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, H.pos.2⟩⟩
  exact (bulk_ext_bounds_i H.symm_B H.symm_A H.tau_pos h' h1' H.tau0_pos H.tau0_le H.norm_A H.norm_B
    (by simpa using H.aspect_low) (by simpa using H.aspect_up) hb ⟨hre, hk, h0, h1⟩).2.2.2

/-- Under edge and bulk regularity, Im m is bounded by `lssCm` for bounded spectral
parameters of positive height whose real parts are separated from the atoms. -/
theorem lss_im_mdet_le (H : RegularModel B A τ₀ τ atoms l u)
    (hb : ∀ k, RegBulk B A (l k) (u k) τ c) (hτA : 0 < τA) {z : ℂ} (hre : |z.re| ≤ τ⁻¹)
    (hat : ∀ γ ∈ atoms, τA ≤ |z.re - γ|) (h0 : 0 < z.im) (h1 : z.im ≤ τ⁻¹) :
    (mdet B A z).im ≤ lssCm τ₀ τ τA c := by
  have h' := lssTau_pos H hτA
  have hle : lssTau τ₀ τ τA ≤ tauP τ₀ τ τA := min_le_left _ _
  have h1' : lssTau τ₀ τ τA < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hE : lssTau τ₀ τ τA ≤ edgeTau τ₀ τ := hle.trans (min_le_right _ _)
  have hA : lssTau τ₀ τ τA ≤ τA := hle.trans (min_le_left _ _)
  have hedge : ∀ e : Bool × ι, |z.re - endPt l u e| ≤ lssTau τ₀ τ τA →
      (mdet B A z).im ≤ lssCm τ₀ τ τA c := fun e he =>
    (lss_im_edge H e hre (he.trans hE) h0 h1).trans (le_max_left _ _)
  by_cases hs : z.re ∈ (detLaw B A).support
  · have hs' := hs
    rw [H.supp_eq] at hs'
    rcases hs' with hs' | hs'
    · have := hat _ hs'
      rw [sub_self, abs_zero] at this
      linarith
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hs'
      by_cases c1 : z.re ≤ l k + lssTau τ₀ τ τA
      · exact hedge (false, k) (by
          change |z.re - l k| ≤ _
          rw [abs_of_nonneg (by linarith [hk.1])]; linarith)
      by_cases c2 : u k - lssTau τ₀ τ τA ≤ z.re
      · exact hedge (true, k) (by
          change |z.re - u k| ≤ _
          rw [abs_of_nonpos (by linarith [hk.2])]; linarith)
      exact (lss_im_bulk H (hb k) h' h1' hre ⟨(not_le.mp c1).le, (not_le.mp c2).le⟩ h0 h1).trans
        ((le_max_right _ _).trans (le_max_right _ _))
  · rcases lt_or_ge (Metric.infDist z.re (detLaw B A).support) (lssTau τ₀ τ τA) with hκ | hκ
    · obtain ⟨e, he, -⟩ := H.exists_edge hs hκ fun γ hγ => hA.trans (hat γ hγ)
      exact hedge e (he.le.trans hκ.le)
    · have h2 := (H.out_im h' h1'.le (z := z) ⟨hre, hκ, h0, h1⟩).2.2
      have h3 := H.tau0_pos
      refine h2.trans (le_trans ?_ ((le_max_left _ _).trans (le_max_right _ _)))
      exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-! ### `F` near the atoms -/

/-- The support bound for `RegularModel`. -/
theorem lss_support_le (H : RegularModel B A τ₀ τ atoms l u) {x : ℝ}
    (hx : x ∈ (detLaw B A).support) : |x| ≤ lssC0 τ₀ := by
  have : Nonempty (Fin p) := ⟨⟨0, H.pos.1⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, H.pos.2⟩⟩
  exact lss_support_bound H.symm_B H.symm_A H.tau0_pos H.tau0_le H.norm_A H.norm_B
    (by simpa using H.aspect_up) hx

/-- Under the stated support and regularity bounds, a positive-mass atom is farther
than `edgeTau τ₀ τ` from every endpoint and belongs to no interval component. -/
theorem lss_sep (H : RegularModel B A τ₀ τ atoms l u) (hb : ∀ k, RegBulk B A (l k) (u k) τ c)
    (hτC : lssC0 τ₀ ≤ τ⁻¹) {γ : ℝ} (hγ : detLaw B A {γ} ≠ 0) :
    (∀ e : Bool × ι, edgeTau τ₀ τ < |γ - endPt l u e|) ∧ ∀ k, γ ∉ Icc (l k) (u k) := by
  have : Nonempty (Fin p) := ⟨⟨0, H.pos.1⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, H.pos.2⟩⟩
  have hT := edgeTau_pos H.tau0_pos H.tau_pos
  have hτi : 0 < τ⁻¹ := inv_pos.mpr H.tau_pos
  have hs : γ ∈ (detLaw B A).support := by
    by_contra hc
    obtain ⟨s, hs, hs0⟩ := Measure.notMem_support_iff_exists.mp hc
    exact hγ (measure_mono_null (singleton_subset_iff.mpr (mem_of_mem_nhds hs)) hs0)
  have hre : |γ| ≤ τ⁻¹ := (lss_support_le H hs).trans hτC
  have h1 : ∀ e : Bool × ι, edgeTau τ₀ τ < |γ - endPt l u e| := fun e => by
    by_contra hc
    exact hγ (lss_no_atom H.symm_B H.symm_A hτi fun η h0 h1 =>
      lss_im_edge H e (z := ⟨γ, η⟩) hre (not_lt.mp hc) h0 h1)
  refine ⟨h1, fun k hk => ?_⟩
  have a1 := h1 (false, k)
  have a2 := h1 (true, k)
  change _ < |γ - l k| at a1
  change _ < |γ - u k| at a2
  rw [abs_of_nonneg (by linarith [hk.1])] at a1
  rw [abs_of_nonpos (by linarith [hk.2])] at a2
  have h' : 0 < min (edgeTau τ₀ τ) (1 / 2) := lt_min hT (by norm_num)
  refine hγ (lss_no_atom H.symm_B H.symm_A hτi fun η h0 h1 =>
    lss_im_bulk H (hb k) (z := ⟨γ, η⟩) h' ((min_le_right _ _).trans_lt (by norm_num)) hre
      ⟨?_, ?_⟩ h0 h1)
  · linarith [min_le_left (edgeTau τ₀ τ) (1 / 2)]
  · linarith [min_le_left (edgeTau τ₀ τ) (1 / 2)]

/-- Under the stated regularity and atom assumptions, a neighborhood of the atoms
of radius at most `edgeTau τ₀ τ` has no mass outside those atoms. -/
theorem lss_F_near_atoms (H : RegularModel B A τ₀ τ atoms l u)
    (hb : ∀ k, RegBulk B A (l k) (u k) τ c) (hτC : lssC0 τ₀ ≤ τ⁻¹)
    (hpos : ∀ γ ∈ atoms, detLaw B A {γ} ≠ 0) {s : ℝ} (hs : s ≤ edgeTau τ₀ τ) :
    detLaw B A (Metric.thickening s (atoms : Set ℝ) \ atoms) = 0 := by
  refine measure_mono_null (fun x hx => ?_) (Measure.support_mem_ae (μ := detLaw B A))
  intro hxs
  rw [H.supp_eq] at hxs
  rcases hxs with h | h
  · exact hx.2 h
  · obtain ⟨k, hk⟩ := mem_iUnion.mp h
    obtain ⟨γ, hγ, hd⟩ := Metric.mem_thickening_iff.mp hx.1
    obtain ⟨h1, h2⟩ := lss_sep H hb hτC (hpos γ hγ)
    rw [Real.dist_eq] at hd
    have hd' := abs_lt.mp (hd.trans_le hs)
    by_cases c1 : γ < l k
    · have a := h1 (false, k)
      change _ < |γ - l k| at a
      rw [abs_of_neg (by linarith)] at a
      linarith [hk.1, hd'.2]
    · have c2 : u k < γ := by
        by_contra hc
        exact h2 k ⟨not_lt.mp c1, not_lt.mp hc⟩
      have a := h1 (true, k)
      change _ < |γ - u k| at a
      rw [abs_of_pos (by linarith)] at a
      linarith [hk.2, hd'.1]

end Model

end AnisotropicLocalLaws
