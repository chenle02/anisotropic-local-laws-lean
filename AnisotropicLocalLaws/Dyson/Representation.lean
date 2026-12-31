import AnisotropicLocalLaws.Dyson.IsolatedAtoms

/-! # A Herglotz measure representation for the transformed parameter

`h_representation` represents the normalized trace of A minus the self-energy
as the Stieltjes transform of a finite measure with a mass bound.
`nu_support_subset` places this measure inside the deterministic support.
`nu_atom` excludes mass at deterministic atoms, and `nu_real` gives the real formula
outside the support.
-/

open MeasureTheory Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator BigOperators
open AnisotropicLocalLaws.StieltjesTransform (stieltjes)

namespace AnisotropicLocalLaws

variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ}

section Upper
variable [Nonempty p] [Nonempty n] {z : ℂ}

/-- `Im z |m|² ≤ y Im m`. -/
theorem im_mul_norm_mdet_sq_le (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) :
    z.im * ‖mdet B A z‖ ^ 2 ≤ (Fintype.card p : ℝ) / Fintype.card n * (mdet B A z).im := by
  have hBh : (cx B).IsHermitian := real_symmetric_matrix_hermitian B hB
  have hn : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hs := mdet_spec hB hA hz
  have hw := im_sub_phi_pos hA hz hs.1
  have h1 := hs.2
  rw [trace_Mof_eq_pC (n := n) hBh hw] at h1
  have h2 := DysonExistence.norm_pC_sq_le (v := hBh.eigenvalues) hn (z - phi A (mdet B A z))
  have h3 := Denominators.im_pC (Fintype.card n : ℝ) hBh.eigenvalues
    (z - phi A (mdet B A z))
  rw [← h1] at h2 h3
  have h4 : z.im ≤ (z - phi A (mdet B A z)).im := im_le_im_hdet hB hA hz
  have h5 := DysonExistence.alphaT_nonneg (v := hBh.eigenvalues) hn (z - phi A (mdet B A z))
  calc z.im * ‖mdet B A z‖ ^ 2 ≤ z.im * ((Fintype.card p : ℝ) / Fintype.card n *
        DysonExistence.alphaT (Fintype.card n : ℝ) hBh.eigenvalues
          (z - phi A (mdet B A z))) := mul_le_mul_of_nonneg_left h2 hz.le
    _ = (Fintype.card p : ℝ) / Fintype.card n * (DysonExistence.alphaT (Fintype.card n : ℝ)
        hBh.eigenvalues (z - phi A (mdet B A z)) * z.im) := by ring
    _ ≤ (Fintype.card p : ℝ) / Fintype.card n * (DysonExistence.alphaT (Fintype.card n : ℝ)
        hBh.eigenvalues (z - phi A (mdet B A z)) * (z - phi A (mdet B A z)).im) := by gcongr
    _ = _ := by rw [h3]; rfl

/-- `|m| ≤ (y/Im z) |1 + a m|` for real `a`. -/
theorem norm_mdet_le_one_add (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (a : ℝ) :
    ‖mdet B A z‖ ≤ (Fintype.card p : ℝ) / Fintype.card n / z.im * ‖1 + (a : ℂ) * mdet B A z‖ := by
  have h1 := im_mul_norm_mdet_sq_le hB hA hz
  have hm := (mdet_spec hB hA hz).1
  set m := mdet B A z
  set y : ℝ := (Fintype.card p : ℝ) / Fintype.card n with hy
  have hy0 : 0 ≤ y := by positivity
  have hm0 : 0 < ‖m‖ := norm_pos_iff.mpr fun h => by rw [h] at hm; exact lt_irrefl _ hm
  have h2 : m.im ≤ ‖1 + (a : ℂ) * m‖ * ‖m‖ := by
    have e : ((1 + (a : ℂ) * m) * (starRingEnd ℂ) m).im = -m.im := by
      simp only [Complex.mul_im, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.conj_im, Complex.conj_re, Complex.add_im, Complex.one_im]
      ring
    have h3 := Complex.abs_im_le_norm ((1 + (a : ℂ) * m) * (starRingEnd ℂ) m)
    rw [e, abs_neg, abs_of_pos hm, norm_mul, Complex.norm_conj] at h3
    exact h3
  rw [div_mul_eq_mul_div, le_div_iff₀ hz]
  refine le_of_mul_le_mul_right ?_ hm0
  calc ‖m‖ * z.im * ‖m‖ = z.im * ‖m‖ ^ 2 := by ring
    _ ≤ y * m.im := h1
    _ ≤ y * (‖1 + (a : ℂ) * m‖ * ‖m‖) := mul_le_mul_of_nonneg_left h2 hy0
    _ = _ := by ring

omit [Nonempty n] in
theorem trace_eq_sum_eigList (hA : Aᵀ = A) : A.trace = ∑ i, eigList hA i := by
  have hAh : (cx A).IsHermitian := real_symmetric_matrix_hermitian A hA
  have h1 := hAh.trace_eq_sum_eigenvalues
  rw [trace_cx] at h1
  have h2 : A.trace = ∑ i, hAh.eigenvalues i := by
    apply Complex.ofReal_injective
    rw [h1]
    push_cast
    rfl
  rw [h2]
  simp only [eigList_eq hA hAh]
  exact (Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin _)) hAh.eigenvalues).symm

/-- `|n⁻¹ Tr A - φ(m(z))| ≤ (y/n) Tr A² / Im z`. -/
theorem norm_trace_sub_phi_le (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) :
    ‖(((Fintype.card n : ℝ)⁻¹ * A.trace : ℝ) : ℂ) - phi A (mdet B A z)‖ ≤
      (Fintype.card p : ℝ) / Fintype.card n / Fintype.card n * (∑ i, eigList hA i ^ 2) / z.im := by
  have hAh : (cx A).IsHermitian := real_symmetric_matrix_hermitian A hA
  have hn : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hm := (mdet_spec hB hA hz).1
  have key := norm_mdet_le_one_add hB hA hz
  set m := mdet B A z
  set y : ℝ := (Fintype.card p : ℝ) / Fintype.card n
  have e1 : phi A m = (Fintype.card n : ℂ)⁻¹ *
      ∑ i, (eigList hA i : ℂ) / (1 + (eigList hA i : ℂ) * m) := by
    rw [phi_eq_cQA hAh hm, EdgeCoefficients.cQA, Complex.ofReal_natCast]
    simp only [eigList_eq hA hAh]
    rw [Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin _))
      fun i => (hAh.eigenvalues i : ℂ) / (1 + (hAh.eigenvalues i : ℂ) * m)]
  have e2 : (((Fintype.card n : ℝ)⁻¹ * A.trace : ℝ) : ℂ) - phi A m = (Fintype.card n : ℂ)⁻¹ *
      ∑ i, (eigList hA i : ℂ) ^ 2 * (m / (1 + (eigList hA i : ℂ) * m)) := by
    rw [e1, trace_eq_sum_eigList hA]
    push_cast
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have h0 : 1 + (eigList hA i : ℂ) * m ≠ 0 := one_add_real_mul_ne hm _
    field_simp
    ring
  rw [e2, norm_mul, norm_inv, Complex.norm_natCast]
  have h1 : ‖∑ i, (eigList hA i : ℂ) ^ 2 * (m / (1 + (eigList hA i : ℂ) * m))‖ ≤
      ∑ i, eigList hA i ^ 2 * (y / z.im) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_div]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [div_le_iff₀ (norm_pos_iff.mpr (one_add_real_mul_ne hm _))]
    exact key _
  calc _ ≤ (Fintype.card n : ℝ)⁻¹ * ∑ i, eigList hA i ^ 2 * (y / z.im) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by rw [← Finset.sum_mul]; ring

/-- The difference `n⁻¹ Tr A - φ(m(z))` is the Stieltjes transform of a finite
measure ν with mass at most `(p/n²) ∑ a_i²`. -/
theorem h_representation (hB : Bᵀ = B) (hA : Aᵀ = A) :
    ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ ν.real univ ≤ (Fintype.card p : ℝ) / Fintype.card n /
        Fintype.card n * ∑ i, eigList hA i ^ 2 ∧
      ∀ z : ℂ, 0 < z.im →
        (((Fintype.card n : ℝ)⁻¹ * A.trace : ℝ) : ℂ) - phi A (mdet B A z) = stieltjes ν z := by
  refine HerglotzRepresentation.herglotzBorel
    (fun z => (((Fintype.card n : ℝ)⁻¹ * A.trace : ℝ) : ℂ) - phi A (mdet B A z)) _
    (fun z hz => ?_) (fun z hz => ?_) fun z hz => norm_trace_sub_phi_le hB hA hz
  · have hz' : 0 < z.im := hz
    have h1 := phi_hasDerivAt A (isUnit_one_add_smul hA (mdet_spec hB hA hz').1)
    exact ((h1.comp z (mdet_hasDerivAt hB hA hz')).const_sub _).differentiableAt
      |>.differentiableWithinAt
  · rw [Complex.sub_im, Complex.ofReal_im]
    linarith [phi_im_nonpos hA (mdet_spec hB hA hz).1]

end Upper

section Measure
variable [Nonempty p] [Nonempty n] {ν : Measure ℝ} [IsFiniteMeasure ν] {c : ℝ}

/-- `φ(y S_F(w))` is Lipschitz near a point off the support of `F`. -/
theorem phi_stieltjes_lipschitz (hB : Bᵀ = B) (hA : Aᵀ = A) {E : ℝ}
    (hE : E ∉ (detLaw B A).support) : ∃ K > 0, ∃ δ > 0,
      ∀ w ∈ Metric.ball (E : ℂ) δ, ∀ w' ∈ Metric.ball (E : ℂ) δ,
        ‖phi A ((((Fintype.card p : ℝ) / Fintype.card n : ℝ) : ℂ) * stieltjes (detLaw B A) w) -
          phi A ((((Fintype.card p : ℝ) / Fintype.card n : ℝ) : ℂ) * stieltjes (detLaw B A) w')‖ ≤
          K * ‖w - w'‖ := by
  obtain ⟨d, hd, h⟩ := exists_dist_of_notMem_support hE
  set y : ℂ := (((Fintype.card p : ℝ) / Fintype.card n : ℝ) : ℂ) with hy
  set f : ℂ → ℂ := fun w => y * stieltjes (detLaw B A) w with hf
  have hdf : DifferentiableOn ℂ f (Metric.ball (E : ℂ) d) :=
    (stieltjes_differentiableOn_ball _ h).const_mul y
  have hfE : f E = (mReal p n (detLaw B A) E : ℂ) := by
    simp only [hf]
    rw [stieltjes_ofReal_eq_stj, hy, ← Complex.ofReal_mul]; rfl
  have hu : IsUnit (1 + f E • cx A) := by
    obtain ⟨a, -, b⟩ := gap_forward hB hA hE
    have h1 := (mem_admD_iff.mp a.1).2
    rwa [extMtC_ofReal, b, ← hfE] at h1
  have hc : ContinuousAt (fun w => 1 + f w • cx A) (E : ℂ) := by
    have h1 := (hdf.differentiableAt (Metric.ball_mem_nhds _ hd)).continuousAt
    exact continuousAt_const.add (h1.smul continuousAt_const)
  have ev : ∀ᶠ w : ℂ in 𝓝 (E : ℂ), DifferentiableAt ℂ (fun w => phi A (f w)) w := by
    filter_upwards [hc.eventually_mem (Units.isOpen.mem_nhds hu),
      Metric.ball_mem_nhds _ hd] with w h1 h2
    exact (phi_hasDerivAt A h1).differentiableAt.comp w
      (hdf.differentiableAt (Metric.isOpen_ball.mem_nhds h2))
  have han : AnalyticAt ℂ (fun w => phi A (f w)) (E : ℂ) :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr ev
  obtain ⟨K, hK0, hK⟩ := han.hasStrictDerivAt.hasStrictFDerivAt.isBigO_sub.exists_pos
  have h3 := hK.bound
  rw [nhds_prod_eq] at h3
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.eventually_prod_iff.mp h3
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.mp (hP.and hQ)
  exact ⟨K, hK0, δ, hδ, fun w hw w' hw' => hPQ (hb w hw).1 (hb w' hw').2⟩

/-- A representing measure for `c - φ(m(z))` is supported in the deterministic support. -/
theorem nu_support_subset (hB : Bᵀ = B) (hA : Aᵀ = A)
    (hν : ∀ z : ℂ, 0 < z.im → (c : ℂ) - phi A (mdet B A z) = stieltjes ν z) :
    ν.support ⊆ (detLaw B A).support := by
  intro E hEν
  by_contra hE
  obtain ⟨K, hK, δ, hδ, hL⟩ := phi_stieltjes_lipschitz hB hA hE
  refine notMem_support_of_im_le (F := ν) (r := δ / 2) (η0 := δ / 2) (C := K) (by positivity)
    (by positivity) hK.le (fun x hx η hη hη1 => ?_) hEν
  obtain ⟨p1, p2, p3⟩ := edge_point x η
  set w : ℂ := (x : ℂ) + (η : ℂ) * Complex.I with hw
  have hwim : 0 < w.im := by rw [p2]; exact hη
  have hx1 : |x - E| < δ / 2 := abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hwb : w ∈ Metric.ball (E : ℂ) δ := by
    rw [Metric.mem_ball, dist_eq_norm]
    refine (p3 E hη).trans_lt ?_
    linarith
  have hxb : (x : ℂ) ∈ Metric.ball (E : ℂ) δ := by
    rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    linarith
  have h1 := hL w hwb x hxb
  rw [stieltjes_ofReal_eq_stj, ← Complex.ofReal_mul, phi_ofReal, ← mdet_rep hB hA w hwim,
    show w - (x : ℂ) = (η : ℂ) * Complex.I by rw [hw]; ring, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_of_nonneg hη.le] at h1
  have h2 := (Complex.abs_im_le_norm _).trans h1
  rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at h2
  have h3 := phi_im_nonpos hA (mdet_spec hB hA hwim).1
  rw [← hν w hwim, Complex.sub_im, Complex.ofReal_im, zero_sub]
  exact ⟨by linarith, by rw [← abs_of_nonpos h3]; exact h2⟩

/-- A representing measure for `c - φ(m(z))` has zero mass at each deterministic atom. -/
theorem nu_atom (hB : Bᵀ = B) (hA : Aᵀ = A)
    (hν : ∀ z : ℂ, 0 < z.im → (c : ℂ) - phi A (mdet B A z) = stieltjes ν z) {γ : ℝ}
    (hγ : 0 < (detLaw B A).real {γ}) : ν {γ} = 0 := by
  have hrk := (atom_pos_iff hB hA).mp hγ
  have hρ := atomRho_pos hrk
  have hb : ∀ η : ℝ, 0 < η →
      ‖(η : ℂ) * stieltjes ν ⟨γ, η⟩‖ ≤ η * (|c| + (η + η / atomRho B A γ)) := by
    intro η hη
    have hz : 0 < (⟨γ, η⟩ : ℂ).im := hη
    have h1 := atomRho_mul_le hB hA hz hrk
    have e : ‖(⟨γ, η⟩ : ℂ) - γ‖ = η := by
      have : (⟨γ, η⟩ : ℂ) - γ = (η : ℂ) * Complex.I := by apply Complex.ext <;> simp
      rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hη.le]
    rw [e, mul_comm, ← le_div_iff₀ hρ] at h1
    have h2 : ‖phi A (mdet B A ⟨γ, η⟩)‖ ≤ η + η / atomRho B A γ := by
      have h3 : phi A (mdet B A ⟨γ, η⟩) = ((⟨γ, η⟩ : ℂ) - γ) -
          ((⟨γ, η⟩ : ℂ) - phi A (mdet B A ⟨γ, η⟩) - γ) := by ring
      rw [h3]
      refine (norm_sub_le _ _).trans ?_
      rw [e]; linarith
    rw [← hν _ hz, norm_mul, Complex.norm_real, Real.norm_of_nonneg hη.le]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) hη.le
    rw [Complex.norm_real, Real.norm_eq_abs]
    linarith
  have h0 : Tendsto (fun η : ℝ => η * (|c| + (η + η / atomRho B A γ))) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Continuous fun η : ℝ => η * (|c| + (η + η / atomRho B A γ)) := by fun_prop
    have h2 := h1.tendsto 0
    rw [zero_mul] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun η : ℝ => (η : ℂ) * stieltjes ν ⟨γ, η⟩) (𝓝[>] 0) (𝓝 0) :=
    squeeze_zero_norm' (by filter_upwards [self_mem_nhdsWithin] with η hη using hb η hη) h0
  have h2 := tendsto_nhds_unique (lss_tendsto_mul_stieltjes ν γ) h1
  have h3 : ((ν.real {γ} : ℝ) : ℂ) = 0 := (mul_eq_zero.mp h2).resolve_right Complex.I_ne_zero
  exact (measureReal_eq_zero_iff (by finiteness)).mp (by exact_mod_cast h3)

/-- Outside the deterministic support, the real self-energy equals c minus the
real Stieltjes transform of the representing measure. -/
theorem nu_real (hB : Bᵀ = B) (hA : Aᵀ = A)
    (hν : ∀ z : ℂ, 0 < z.im → (c : ℂ) - phi A (mdet B A z) = stieltjes ν z) {x : ℝ}
    (hx : x ∉ (detLaw B A).support) :
    phiA (eigList hA) (Fintype.card n)
      ((Fintype.card p : ℝ) / Fintype.card n * stj (detLaw B A) x) = c - stj ν x := by
  obtain ⟨d, hd, h⟩ := exists_dist_of_notMem_support fun h => hx (nu_support_subset hB hA hν h)
  have h1 := stieltjes_tendsto_off ν hd h
  have h2 := tendsto_h_off hB hA hx (gapD_second hB hA hx)
  have hl : Tendsto (fun η : ℝ => (⟨x, η⟩ : ℂ)) (𝓝[>] 0) (𝓝 (x : ℂ)) := by
    have h3 : Continuous fun η : ℝ => (⟨x, η⟩ : ℂ) :=
      Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)
    exact tendsto_nhdsWithin_of_tendsto_nhds (h3.tendsto 0)
  have h4 := (h2.sub hl).const_add (c : ℂ)
  have h5 := tendsto_nhds_unique h1 (h4.congr' (by
    filter_upwards [self_mem_nhdsWithin] with η hη
    rw [← hν ⟨x, η⟩ hη]; ring))
  have h6 : stj ν x = c + (x - phiA (eigList hA) (Fintype.card n)
      ((Fintype.card p : ℝ) / Fintype.card n * stj (detLaw B A) x) - x) := by
    exact_mod_cast h5
  linarith

end Measure

end AnisotropicLocalLaws
