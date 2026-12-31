import AnisotropicLocalLaws.Dyson.BoundaryLimit

/-! # Analytic continuation at real spectral parameters

`zS_deriv_ne_zero` proves that the inverse Dyson map has nonzero derivative
at an upper half-plane point whose image is real.
`IsSol.analytic_bdry` extends a scalar Dyson solution analytically near a real
point when its transformed parameter converges to the upper half-plane.
-/

open Set Filter Topology

noncomputable section

namespace AnisotropicLocalLaws

open AnisotropicLocalLaws.EdgeCoefficients (cQA cBeta)
open AnisotropicLocalLaws.EdgeBranch (pC)
open AnisotropicLocalLaws.DysonExistence (alphaT betaT)
open AnisotropicLocalLaws.Denominators (im_pC im_cQA)

variable {κ ι : Type*} {N : ℝ} {v : ι → ℝ} {d : κ → ℝ}

/-- `|x|² - Re(x²) = 2 (Im x)²`. -/
theorem norm_sq_sub_sq_re (x : ℂ) : ‖x‖ ^ 2 - (x ^ 2).re = 2 * x.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, sq x, Complex.mul_re]
  ring

/-- A real number minus a point of the upper half-plane is not zero. -/
theorem ofReal_sub_ne_zero (v : ι → ℝ) {h : ℂ} (hh : 0 < h.im) (j : ι) :
    (v j : ℂ) - h ≠ 0 := fun h0 => by
  have h1 := congrArg Complex.im h0
  simp at h1
  linarith

/-- `P_B` is analytic away from the eigenvalues of `B`. -/
theorem analyticAt_pC [Fintype ι] {c : ℂ} (hc : ∀ j, (v j : ℂ) - c ≠ 0) :
    AnalyticAt ℂ (pC N v) c := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  have h1 : ∀ᶠ z in 𝓝 c, ∀ j, (v j : ℂ) - z ≠ 0 :=
    Filter.eventually_all.mpr fun j =>
      (continuousAt_const.sub continuousAt_id).eventually_ne (hc j)
  filter_upwards [h1] with z hz
  exact (EdgeBranch.pC_hasDerivAt N v hz).differentiableAt

/-- The derivative of `z(h)` does not vanish at a point `h` of the upper half-plane at which
`z(h)` is real.  Here `s = P_B(h)`. -/
theorem deriv_factor_ne_zero [Fintype κ] [Fintype ι] (hN : 0 < N) {h s : ℂ} (hh : 0 < h.im)
    (hs : s = pC N v h) (hp : ∀ i, 1 + (d i : ℂ) * s ≠ 0) (hz : (h + cQA N d s).im = 0) :
    1 + -cBeta N d s * ((N : ℂ)⁻¹ * ∑ j, (((v j : ℂ) - h) ^ 2)⁻¹) ≠ 0 := by
  intro hD
  have hNc : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN.ne'
  have hsim : s.im = alphaT N v h * h.im := by
    rw [hs]
    exact im_pC N v h
  have hqim : (cQA N d s).im = -(betaT N d s * s.im) := im_cQA N d hp
  have hα0 : 0 ≤ alphaT N v h := DysonExistence.alphaT_nonneg (v := v) hN h
  -- `Im z(h) = Im h (1 - α β)`
  have hab : alphaT N v h * betaT N d s = 1 := by
    rw [Complex.add_im, hqim, hsim] at hz
    have h1 : h.im * (1 - alphaT N v h * betaT N d s) = 0 := by linear_combination hz
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact absurd h2 hh.ne'
    · linarith
  have hαpos : 0 < alphaT N v h := by
    rcases hα0.eq_or_lt with h0 | h0
    · rw [← h0, zero_mul] at hab
      exact absurd hab zero_ne_one
    · exact h0
  have hsim_pos : 0 < s.im := by
    rw [hsim]
    exact mul_pos hαpos hh
  have hprod : cBeta N d s * ((N : ℂ)⁻¹ * ∑ j, (((v j : ℂ) - h) ^ 2)⁻¹) = 1 := by
    linear_combination -hD
  obtain ⟨u, hu⟩ : ∃ u : ι → ℂ, ∀ j, u j = ((v j : ℂ) - h)⁻¹ := ⟨_, fun _ => rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : κ → ℂ, ∀ i, w i = (d i : ℂ) / (1 + (d i : ℂ) * s) :=
    ⟨_, fun _ => rfl⟩
  have hS1 : ∑ j, ‖u j‖ ^ 2 = N * alphaT N v h := by
    unfold alphaT
    rw [mul_inv_cancel_left₀ hN.ne']
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hu, norm_inv, inv_pow, one_div]
  have hS2 : ∑ i, ‖w i‖ ^ 2 = N * betaT N d s := by
    unfold betaT
    rw [mul_inv_cancel_left₀ hN.ne']
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hw, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hS3 : ∑ j, u j ^ 2 = (N : ℂ) * ((N : ℂ)⁻¹ * ∑ j, (((v j : ℂ) - h) ^ 2)⁻¹) := by
    rw [mul_inv_cancel_left₀ hNc]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hu, inv_pow]
  have hS4 : ∑ i, w i ^ 2 = (N : ℂ) * cBeta N d s := by
    unfold cBeta
    rw [mul_inv_cancel_left₀ hNc]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hw, div_pow]
  have hS5 : ∑ j, u j = (N : ℂ) * s := by
    rw [hs]
    unfold pC
    rw [mul_inv_cancel_left₀ hNc]
    exact Finset.sum_congr rfl fun j _ => hu j
  -- `Re (N² z'(h)) = 2 ∑ (Im (w_i u_j))²`
  have e1 : ∀ i j, 2 * (w i * u j).im ^ 2 =
      ‖w i‖ ^ 2 * ‖u j‖ ^ 2 - (w i ^ 2 * u j ^ 2).re := by
    intro i j
    rw [← mul_pow, ← mul_pow, ← norm_mul, norm_sq_sub_sq_re]
  have e2 : ∑ i, ∑ j, 2 * (w i * u j).im ^ 2 =
      (∑ i, ‖w i‖ ^ 2) * (∑ j, ‖u j‖ ^ 2) - ((∑ i, w i ^ 2) * (∑ j, u j ^ 2)).re := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Complex.re_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => e1 i j
  have e3 : (N : ℂ) * cBeta N d s * ((N : ℂ) * ((N : ℂ)⁻¹ * ∑ j, (((v j : ℂ) - h) ^ 2)⁻¹)) =
      ((N * N : ℝ) : ℂ) := by
    push_cast
    linear_combination (N : ℂ) * (N : ℂ) * hprod
  have hsum : ∑ i, ∑ j, 2 * (w i * u j).im ^ 2 = 0 := by
    rw [e2, hS1, hS2, hS3, hS4, e3, Complex.ofReal_re]
    linear_combination (N * N) * hab
  have him : ∀ i j, (w i * u j).im = 0 := by
    intro i j
    have hnn : ∀ i ∈ (Finset.univ : Finset κ), 0 ≤ ∑ j, 2 * (w i * u j).im ^ 2 :=
      fun i _ => Finset.sum_nonneg fun j _ => by positivity
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum i (Finset.mem_univ i)
    have hnn2 : ∀ j ∈ (Finset.univ : Finset ι), 0 ≤ 2 * (w i * u j).im ^ 2 :=
      fun j _ => by positivity
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg hnn2).mp h1 j (Finset.mem_univ j)
    have h3 : (w i * u j).im ^ 2 = 0 := by linarith
    exact (pow_eq_zero_iff two_ne_zero).mp h3
  -- hence every `d_i` vanishes, which contradicts `α β = 1`
  have hd0 : ∀ i, d i = 0 := by
    intro i
    have h1 : (w i * ((N : ℂ) * s)).im = 0 := by
      rw [← hS5, Finset.mul_sum, Complex.im_sum]
      exact Finset.sum_eq_zero fun j _ => him i j
    have h2 : (w i * s).im = 0 := by
      have e : w i * ((N : ℂ) * s) = (N : ℂ) * (w i * s) := by ring
      rw [e, Complex.im_ofReal_mul] at h1
      exact (mul_eq_zero.mp h1).resolve_left hN.ne'
    have ht : (1 + (d i : ℂ) * s) * (1 + (d i : ℂ) * s)⁻¹ = 1 := mul_inv_cancel₀ (hp i)
    have e : w i * s = 1 - (1 + (d i : ℂ) * s)⁻¹ := by
      rw [hw, div_eq_mul_inv]
      linear_combination ht
    rw [e, Complex.sub_im, Complex.one_im, Complex.inv_im, zero_sub, neg_div, neg_neg] at h2
    have h3 : (1 + (d i : ℂ) * s).im = 0 := by
      rcases div_eq_zero_iff.mp h2 with h4 | h4
      · exact h4
      · exact absurd (Complex.normSq_eq_zero.mp h4) (hp i)
    rw [Complex.add_im, Complex.one_im, Complex.im_ofReal_mul, zero_add] at h3
    exact (mul_eq_zero.mp h3).resolve_right hsim_pos.ne'
  have hβ0 : betaT N d s = 0 := by
    unfold betaT
    have h0 : ∀ i ∈ (Finset.univ : Finset κ), d i ^ 2 / ‖1 + (d i : ℂ) * s‖ ^ 2 = 0 := by
      intro i _
      rw [hd0 i]
      simp
    rw [Finset.sum_eq_zero h0, mul_zero]
  rw [hβ0, mul_zero] at hab
  exact zero_ne_one hab

/-- **`z'(h) ≠ 0` where `z(h)` is real**, `h` in the upper half-plane. -/
theorem zS_deriv_ne_zero [Fintype κ] [Fintype ι] [Nonempty ι] (hN : 0 < N) {h : ℂ}
    (hh : 0 < h.im) (hz : (zS N v d h).im = 0) : deriv (zS N v d) h ≠ 0 := by
  have hu : ∀ i, 1 + (d i : ℂ) * pC N v h ≠ 0 :=
    (Denominators.denominators_of_im hN v d (z := Complex.I) (by simp)
      (pC_im_pos hN v hh)).1
  rw [(zS_hasDerivAt (ofReal_sub_ne_zero v hh) hu).deriv]
  exact deriv_factor_ne_zero hN hh rfl hu hz

/-- **Analytic continuation of the solution across a real point.**  Let `s` solve the scalar
Dyson equation on the upper half-plane and let `h(z) = z - q_A(s(z))` tend to a point `c`
with `Im c > 0` and `z(c) = E` as `z → E` in the upper half-plane, `E` real.  Then there is
a function `G`, analytic at `E`, with `s = G` on the upper half-plane near `E`. -/
theorem IsSol.analytic_bdry [Fintype κ] [Fintype ι] [Nonempty ι] {s : ℂ → ℂ} (hN : 0 < N)
    (H : IsSol N v d s) {E : ℝ} {c : ℂ} (hc : 0 < c.im) (hzc : zS N v d c = (E : ℂ))
    (hlim : Tendsto (fun z => z - cQA N d (s z)) (𝓝[{z : ℂ | 0 < z.im}] (E : ℂ)) (𝓝 c)) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G (E : ℂ) ∧ ∀ᶠ w in 𝓝 (E : ℂ), 0 < w.im → s w = G w := by
  have hf : AnalyticAt ℂ (zS N v d) c := analyticAt_zS_of_im_pos hN hc
  have hf' : deriv (zS N v d) c ≠ 0 :=
    zS_deriv_ne_zero hN hc (by rw [hzc]; exact Complex.ofReal_im E)
  obtain ⟨g, hg, hgl, hgc⟩ : ∃ g : ℂ → ℂ, AnalyticAt ℂ g (E : ℂ) ∧
      (∀ᶠ x in 𝓝 c, g (zS N v d x) = x) ∧ g (E : ℂ) = c := by
    refine ⟨hf.hasStrictDerivAt.localInverse _ _ _ hf', ?_,
      hf.hasStrictDerivAt.eventually_left_inverse hf', ?_⟩
    · have h1 := hf.analyticAt_localInverse hf'
      rwa [hzc] at h1
    · have h1 := (hf.hasStrictDerivAt.eventually_left_inverse hf').self_of_nhds
      rwa [hzc] at h1
  have hpC : AnalyticAt ℂ (pC N v) (g (E : ℂ)) := by
    rw [hgc]
    exact analyticAt_pC (ofReal_sub_ne_zero v hc)
  refine ⟨pC N v ∘ g, hpC.comp hg, ?_⟩
  have h1 : ∀ᶠ w in 𝓝[{z : ℂ | 0 < z.im}] (E : ℂ),
      g (zS N v d (w - cQA N d (s w))) = w - cQA N d (s w) := hlim.eventually hgl
  filter_upwards [eventually_nhdsWithin_iff.mp h1] with w hw hwim
  have h3 := hw hwim
  rw [H.zS_apply hwim] at h3
  rw [Function.comp_apply, h3]
  exact (H.sol w hwim).2

end AnisotropicLocalLaws
