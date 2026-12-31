import AnisotropicLocalLaws.Component.LineAboveGap

/-! # Real boundary values outside the support

`hReal` defines the real boundary value of h, and `line_bounds` bounds the resolvents
on the vertical line above a point separated from the limiting measure.
`hReal_mem_DomPlus` places this boundary value in the positive-derivative domain.
`Ioo_subset_DomPlus` includes a surrounding interval in that domain.
-/

open MeasureTheory Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  [Nonempty p] [Nonempty n] {B : Matrix p p ℝ} {A : Matrix n n ℝ} {F : Measure ℝ}

/-- `h_E = E - φ(m(E))`. -/
noncomputable def hReal (p : Type*) [Fintype p] (A : Matrix n n ℝ) (F : Measure ℝ) (E : ℝ) : ℝ :=
  E - phiReal A (mReal p n F E)

/-- A positive separation from the measure and a bound on h give uniform bounds on M and R
above E, together with `Im h(E + iη) ≤ Kη` for `0 < η ≤ 1`. -/
theorem line_bounds (hB : Bᵀ = B) (hA : Aᵀ = A) (hF : IsLimitLaw B A F) {E d c : ℝ} (hd : 0 < d)
    (hE : ∀ᵐ t ∂F, d ≤ |t - E|)
    (hh : ∀ η : ℝ, 0 < η → η ≤ 1 → ‖hdet B A (zpt E η)‖ ≤ c) :
    ∃ K : ℝ, 0 < K ∧ ∀ η : ℝ, 0 < η → η ≤ 1 →
      ‖Mof B (zpt E η) (phi A (mdet B A (zpt E η)))‖ ≤ K ∧
      ‖Rof A (mdet B A (zpt E η))‖ ≤ K ∧ (hdet B A (zpt E η)).im ≤ K * η := by
  have hn : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hy : 0 < yr p n := yr_pos
  have hc : 0 ≤ c := (norm_nonneg _).trans (hh 1 one_pos le_rfl)
  set b := ‖cx B‖ + 1
  have hbc : 0 < b + c := by positivity
  set a0 := yr p n / (b + c) ^ 2
  have ha0 : 0 < a0 := by positivity
  set K1 := √(Fintype.card n * (yr p n / d ^ 2))
  set K2 := √(Fintype.card n * a0⁻¹)
  set mm := |mReal p n F E| + yr p n / d ^ 2
  refine ⟨K1 + (1 + mm * K2) + a0⁻¹ * (yr p n / d ^ 2), by positivity, fun η hη hη1 => ?_⟩
  have hz : 0 < (zpt E η).im := by rw [zpt_im]; exact hη
  have hm := (mdet_spec hB hA hz).1
  have hm1 := im_mdet_le hF hd hE hη
  have hK1 : 0 ≤ K1 := Real.sqrt_nonneg _
  have hK2 : 0 ≤ K2 := Real.sqrt_nonneg _
  have hmm : 0 ≤ mm := by positivity
  have hyd : 0 ≤ a0⁻¹ * (yr p n / d ^ 2) := by positivity
  have hIm : (hdet B A (zpt E η)).im ≤ a0⁻¹ * (mdet B A (zpt E η)).im := by
    rw [← div_eq_inv_mul, le_div_iff₀ ha0, mul_comm]
    exact im_hdet_le hB hA hz (by simp [b]) (hh η hη hη1)
  refine ⟨?_, ?_, ?_⟩
  · have h1 := hs2_M_le hB hA hz
    rw [zpt_im] at h1
    have h2 : (Fintype.card n : ℝ)⁻¹ * hs2 (Mof B (zpt E η) (phi A (mdet B A (zpt E η)))) ≤
        yr p n / d ^ 2 := by
      refine le_of_mul_le_mul_left ((h1.trans hm1).trans (le_of_eq ?_)) hη
      ring
    rw [inv_mul_le_iff₀ hn] at h2
    have := (norm_sq_le_hs2 _).trans (Real.sqrt_le_sqrt h2)
    have h3 : 0 ≤ mm * K2 := by positivity
    linarith
  · have h1 := (hs2_AR_le hB hA hz).trans hIm
    rw [mul_comm] at h1
    have h2 := le_of_mul_le_mul_right h1 hm
    rw [inv_mul_le_iff₀ hn] at h2
    have h3 := (norm_sq_le_hs2 _).trans (Real.sqrt_le_sqrt h2)
    have hU := isUnit_one_add_smul hA hm
    have h4 : (1 + mdet B A (zpt E η) • cx A) * Rof A (mdet B A (zpt E η)) = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hU)
    have h5 : Rof A (mdet B A (zpt E η)) =
        1 - mdet B A (zpt E η) • (cx A * Rof A (mdet B A (zpt E η))) := by
      rw [add_mul, one_mul, Matrix.smul_mul] at h4
      exact eq_sub_of_add_eq h4
    have h6 : ‖mdet B A (zpt E η)‖ ≤ mm := by
      have g1 := norm_mdet_sub_le hF hd hE hη
      have g2 := norm_add_le (mdet B A (zpt E η) - (mReal p n F E : ℂ)) (mReal p n F E : ℂ)
      rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at g2
      have g3 : yr p n * η / d ^ 2 ≤ yr p n / d ^ 2 := by
        gcongr; nlinarith
      simp only [mm]; linarith
    have h7 : ‖Rof A (mdet B A (zpt E η))‖ ≤ 1 + mm * K2 := by
      rw [h5]
      refine (norm_sub_le _ _).trans (add_le_add (by rw [norm_one]) ?_)
      rw [norm_smul]
      exact mul_le_mul h6 h3 (norm_nonneg _) hmm
    linarith
  · have h1 : (hdet B A (zpt E η)).im ≤ a0⁻¹ * (yr p n / d ^ 2) * η := by
      refine hIm.trans ((mul_le_mul_of_nonneg_left hm1 (by positivity)).trans (le_of_eq ?_))
      ring
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hη.le)
    have h3 : 0 ≤ mm * K2 := by positivity
    linarith

/-- Boundary values in Li's support parametrization (2025): if the measure is separated from E
and h is bounded above E, then `I + m(E)A` is invertible, `h_E ∈ 𝒟₊`, `x(h_E) = E`,
`m̃(h_E) = m(E)`, and `|h_E|` obeys the same bound as h. -/
theorem hReal_mem_DomPlus (hB : Bᵀ = B) (hA : Aᵀ = A) (hF : IsLimitLaw B A F) {E d c : ℝ}
    (hd : 0 < d) (hE : ∀ᵐ t ∂F, d ≤ |t - E|)
    (hh : ∀ η : ℝ, 0 < η → η ≤ 1 → ‖hdet B A (zpt E η)‖ ≤ c) :
    IsUnit (1 + (mReal p n F E : ℂ) • cx A) ∧ hReal p A F E ∈ DomPlus B A ∧
      xReal B A (hReal p A F E) = E ∧ mtilde n B (hReal p A F E) = mReal p n F E ∧
      |hReal p A F E| ≤ c := by
  obtain ⟨K, hK, hKb⟩ := line_bounds hB hA hF hd hE hh
  have hy : 0 < yr p n := yr_pos
  set mE : ℂ := (mReal p n F E : ℂ) with hmE
  set hr := hReal p A F E with hhr
  set Cm := yr p n / d ^ 2
  have hCm : 0 < Cm := by positivity
  have hmsub : ∀ η : ℝ, 0 < η → ‖mdet B A (zpt E η) - mE‖ ≤ Cm * η := fun η hη =>
    (norm_mdet_sub_le hF hd hE hη).trans (le_of_eq (by simp only [Cm]; ring))
  have hsol : ∀ η : ℝ, 0 < η → SolvesDyson B A (zpt E η) (mdet B A (zpt E η)) := fun η hη =>
    mdet_spec hB hA (by rw [zpt_im]; exact hη)
  -- `I + m(E) A` is invertible
  have hUA : IsUnit (1 + mE • cx A) := by
    set T := K * (Cm * ‖cx A‖) + 1
    have hT : 0 < T := by positivity
    have hη : 0 < min 1 (1 / T) := by positivity
    set η := min 1 (1 / T)
    have h1 : η * T ≤ 1 := by rw [← le_div_iff₀ hT]; exact min_le_right _ _
    refine isUnit_of_near (isUnit_one_add_smul hA (hsol η hη).1)
      (hKb η hη (min_le_left _ _)).2.1 ?_
    have e : 1 + mdet B A (zpt E η) • cx A - (1 + mE • cx A) =
        (mdet B A (zpt E η) - mE) • cx A := by rw [sub_smul]; abel
    rw [e, norm_smul]
    calc K * (‖mdet B A (zpt E η) - mE‖ * ‖cx A‖) ≤ K * (Cm * η * ‖cx A‖) := by
          gcongr; exact hmsub η hη
      _ = η * T - η := by simp only [T]; ring
      _ < 1 := by linarith
  -- `|h(E + iη) - h_E| ≤ D η`
  set R0 := ‖Rof A mE‖
  have hφ : ∀ η : ℝ, 0 < η → η ≤ 1 → ‖phi A (mdet B A (zpt E η)) - phi A mE‖ ≤
      Cm * (‖cx A‖ * K * ‖cx A‖ * R0) * η := by
    intro η hη hη1
    have hn : (Fintype.card n : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [phi_sub (isUnit_one_add_smul hA (hsol η hη).1) hUA, norm_mul, norm_sub_rev]
    have h2 : ‖Sfac2 A (mdet B A (zpt E η)) mE‖ ≤ ‖cx A‖ * K * ‖cx A‖ * R0 := by
      refine (norm_ninv_trace_le' (n := n) _).trans ?_
      rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]
      refine (norm_mul_le _ _).trans ?_
      gcongr
      refine (norm_mul_le _ _).trans ?_
      gcongr
      refine (norm_mul_le _ _).trans ?_
      gcongr
      exact (hKb η hη hη1).2.1
    calc _ ≤ Cm * η * (‖cx A‖ * K * ‖cx A‖ * R0) :=
          mul_le_mul (hmsub η hη) h2 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  set D := 1 + Cm * (‖cx A‖ * K * ‖cx A‖ * R0)
  have hD : 0 < D := by positivity
  have hrE : (hr : ℂ) = E - phi A mE := by
    rw [hhr, hReal, hmE, phi_ofReal]; push_cast; rfl
  have hhsub : ∀ η : ℝ, 0 < η → η ≤ 1 → ‖hdet B A (zpt E η) - hr‖ ≤ D * η := by
    intro η hη hη1
    have e : hdet B A (zpt E η) - hr =
        (zpt E η - E) - (phi A (mdet B A (zpt E η)) - phi A mE) := by
      rw [hrE, hdet]; ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [zpt_sub, abs_of_pos hη]
    have := hφ η hη hη1
    simp only [D]; linarith
  -- `B - h_E` is invertible
  have hUB : IsUnit (cx B + (0 - (hr : ℂ)) • (1 : Matrix p p ℂ)) := by
    set T := K * D + 1
    have hT : 0 < T := by positivity
    have hη : 0 < min 1 (1 / T) := by positivity
    set η := min 1 (1 / T)
    have h1 : η * T ≤ 1 := by rw [← le_div_iff₀ hT]; exact min_le_right _ _
    refine isUnit_of_near (isUnit_M hB hA (z := zpt E η) (by rw [zpt_im]; exact hη))
      (hKb η hη (min_le_left _ _)).1 ?_
    have e : cx B + (phi A (mdet B A (zpt E η)) - zpt E η) • (1 : Matrix p p ℂ) -
        (cx B + (0 - (hr : ℂ)) • (1 : Matrix p p ℂ)) =
        (-(hdet B A (zpt E η) - hr)) • (1 : Matrix p p ℂ) := by
      rw [add_sub_add_left_eq_sub, ← sub_smul, hdet]; congr 1; ring
    rw [e, norm_smul, norm_neg, norm_one, mul_one]
    calc K * ‖hdet B A (zpt E η) - hr‖ ≤ K * (D * η) := by
          gcongr; exact hhsub η hη (min_le_left _ _)
      _ = η * T - η := by simp only [T]; ring
      _ < 1 := by linarith
  -- limits as `η ↓ 0`
  have hlim : ∀ {f : ℝ → ℂ} {l : ℂ} {C : ℝ}, (∀ η : ℝ, 0 < η → η ≤ 1 → ‖f η - l‖ ≤ C * η) →
      Tendsto f (𝓝[>] 0) (𝓝 l) := by
    intro f l C hf
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun η : ℝ => C * η) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun η : ℝ => C * η) (𝓝 0) (𝓝 (C * 0)) := tendsto_id.const_mul C
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with η hη using hf η hη.1 hη.2.le
  have hh_lim : Tendsto (fun η => hdet B A (zpt E η)) (𝓝[>] 0) (𝓝 (hr : ℂ)) := hlim hhsub
  have hm_lim : Tendsto (fun η => mdet B A (zpt E η)) (𝓝[>] 0) (𝓝 mE) :=
    hlim fun η hη _ => hmsub η hη
  have hmt : ∀ η : ℝ, 0 < η → extMtC n B (hdet B A (zpt E η)) = mdet B A (zpt E η) := by
    intro η hη
    rw [extMtC, hdet, ← Mof_shift]
    exact (hsol η hη).2.symm
  have hmtE : extMtC n B (hr : ℂ) = mE := by
    have h1 := (extMtC_hasDerivAt (n := n) B hUB).continuousAt.tendsto.comp hh_lim
    refine tendsto_nhds_unique (h1.congr' ?_) hm_lim
    filter_upwards [self_mem_nhdsWithin] with η hη using hmt η hη
  have hmtR : mtilde n B hr = mReal p n F E := by
    rw [extMtC_ofReal, hmE] at hmtE; exact_mod_cast hmtE
  have hx : xReal B A hr = E := by
    rw [xReal, hmtR, hhr, hReal]; ring
  have hDom : hr ∈ admD B A := mem_admD_iff.mpr ⟨hUB, by rw [hmtE]; exact hUA⟩
  have habs : |hr| ≤ c := by
    have h1 := le_of_tendsto hh_lim.norm (by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with η hη using hh η hη.1 hη.2.le)
    rwa [Complex.norm_real] at h1
  refine ⟨hUA, ⟨hDom, ?_⟩, hx, hmtR, habs⟩
  -- `x'(h_E) > 0`
  obtain ⟨s, hs, -⟩ := extZC_hasDerivAt hB hA hDom
  rw [(xReal_hasDerivAt hs).deriv]
  by_contra hneg
  rw [not_lt] at hneg
  have hev := (hh_lim.eventually ((hasDerivAt_iff_isLittleO.mp hs).def
    (show 0 < 1 / (2 * D) by positivity))).and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))
  obtain ⟨η, h1, hη⟩ := hev.exists
  have hz : 0 < (zpt E η).im := by rw [zpt_im]; exact hη.1
  have hzt : extZC B A (hdet B A (zpt E η)) = zpt E η := by
    rw [extZC, hmt η hη.1, hdet]; ring
  rw [hzt, extZC_ofReal, hx, smul_eq_mul] at h1
  have h2 := (Complex.abs_im_le_norm _).trans h1
  have h3 : (zpt E η - (E : ℂ) - (hdet B A (zpt E η) - hr) * (s : ℂ)).im =
      η - (hdet B A (zpt E η)).im * s := by
    simp [zpt, Complex.mul_im]
  have h4 := hhsub η hη.1 hη.2.le
  have h5 : 1 / (2 * D) * ‖hdet B A (zpt E η) - hr‖ ≤ η / 2 := by
    calc _ ≤ 1 / (2 * D) * (D * η) := by gcongr
      _ = η / 2 := by field_simp
  have h6 := im_le_im_hdet hB hA hz
  rw [zpt_im] at h6
  rw [h3] at h2
  have h7 := (le_abs_self _).trans (h2.trans h5)
  have h8 : (hdet B A (zpt E η)).im * s ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (hη.1.le.trans h6) hneg
  linarith [hη.1]

/-- A continuous right inverse of a function with `0 < x' ≤ 1` on `𝒟₊`: if `H` maps
`(E - r, E + r)` into `S`, is continuous there and `x(H(E')) = E'`, and `x` has a derivative in
`(0, 1]` at each point of `S`, then `(H(E) - r, H(E) + r) ⊂ S`. -/
theorem Ioo_subset_of_inverse {x H : ℝ → ℝ} {S : Set ℝ} {E r : ℝ} (hr : 0 < r)
    (hx : ∀ h ∈ S, 0 < deriv x h ∧ deriv x h ≤ 1)
    (hH : ∀ E' ∈ Ioo (E - r) (E + r), H E' ∈ S ∧ x (H E') = E' ∧ ContinuousAt H E') :
    Ioo (H E - r) (H E + r) ⊆ S := by
  set J := H '' Ioo (E - r) (E + r)
  have hJS : J ⊆ S := by rintro _ ⟨E', hE', rfl⟩; exact (hH E' hE').1
  have hJ : J.OrdConnected := (isPreconnected_Ioo.image H fun E' hE' =>
    (hH E' hE').2.2.continuousWithinAt).ordConnected
  have hconv : Convex ℝ J := hJ.convex
  have hdiff : ∀ h ∈ J, DifferentiableAt ℝ x h := fun h hh =>
    differentiableAt_of_deriv_ne_zero (hx h (hJS hh)).1.ne'
  have hcont : ContinuousOn x J := fun h hh => (hdiff h hh).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn x J := strictMonoOn_of_deriv_pos hconv hcont fun h hh =>
    (hx h (hJS (interior_subset hh))).1
  have hlip : ∀ h ∈ J, ∀ h' ∈ J, h ≤ h' → x h' - x h ≤ 1 * (h' - h) :=
    hconv.image_sub_le_mul_sub_of_deriv_le hcont
      (fun h hh => (hdiff h (interior_subset hh)).differentiableWithinAt)
      fun h hh => (hx h (hJS (interior_subset hh))).2
  have hE0 : E ∈ Ioo (E - r) (E + r) := ⟨by linarith, by linarith⟩
  have h0 : H E ∈ J := ⟨E, hE0, rfl⟩
  have hx0 := (hH E hE0).2.1
  intro t ht
  have hE1 : E + (t - H E) ∈ Ioo (E - r) (E + r) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h1 : H (E + (t - H E)) ∈ J := ⟨_, hE1, rfl⟩
  have hx1 := (hH _ hE1).2.1
  refine hJS ?_
  rcases le_total (H E) t with hle | hle
  · have h2 : H E ≤ H (E + (t - H E)) := (hmono.le_iff_le h0 h1).mp (by linarith)
    have h3 := hlip _ h0 _ h1 h2
    exact hJ.out h0 h1 ⟨hle, by linarith⟩
  · have h2 : H (E + (t - H E)) ≤ H E := (hmono.le_iff_le h1 h0).mp (by linarith)
    have h3 := hlip _ h1 _ h0 h2
    exact hJ.out h1 h0 ⟨by linarith, hle⟩

/-- If the measure is carried at distance r from E and h has a global linear growth bound,
then `(h_E - r, h_E + r)` lies in the positive-derivative domain. -/
theorem Ioo_subset_DomPlus (hB : Bᵀ = B) (hA : Aᵀ = A) (hF : IsLimitLaw B A F) {E r C : ℝ}
    (hr : 0 < r) (hE : ∀ᵐ t ∂F, r ≤ |t - E|) (hC : 0 ≤ C)
    (hglob : ∀ z : ℂ, 0 < z.im → ‖hdet B A z‖ ≤ C * (1 + ‖z‖)) :
    Ioo (hReal p A F E - r) (hReal p A F E + r) ⊆ DomPlus B A := by
  refine Ioo_subset_of_inverse (x := xReal B A) hr (fun h hh => ⟨hh.2, ?_⟩) fun E' hE' => ?_
  · obtain ⟨s, hs, hs1⟩ := extZC_hasDerivAt hB hA hh.1
    rw [(xReal_hasDerivAt hs).deriv]; exact hs1
  · have hd : 0 < r - |E' - E| := by
      have : |E' - E| < r := abs_lt.mpr ⟨by linarith [hE'.1], by linarith [hE'.2]⟩
      linarith
    have hE1 : ∀ᵐ t ∂F, r - |E' - E| ≤ |t - E'| := hE.mono fun t ht => by
      have := abs_sub_ge (t := t) (x := E') (γ := E)
      linarith
    obtain ⟨hU, h1, h2, -, -⟩ := hReal_mem_DomPlus hB hA hF (c := C * (1 + (|E'| + 1))) hd hE1
      fun η hη hη1 => (hglob _ (by rw [zpt_im]; exact hη)).trans (by
        have := norm_zpt_le E' η
        rw [abs_of_pos hη] at this
        gcongr; linarith)
    refine ⟨h1, h2, ?_⟩
    have := hF.1
    have c1 : ContinuousAt (fun e => mReal p n F e) E' :=
      (stj_continuousAt hd hE1).const_mul _
    have c2 : ContinuousAt (phiReal A) (mReal p n F E') := by
      have h3 := (phi_hasDerivAt A hU).real_of_complex.continuousAt
      have e : (fun u : ℝ => (phi A (u : ℂ)).re) = phiReal A := by
        funext u; rw [phi_ofReal, Complex.ofReal_re]
      rwa [e] at h3
    exact continuousAt_id.sub (ContinuousAt.comp (f := fun e => mReal p n F e) c2 c1)

end AnisotropicLocalLaws
