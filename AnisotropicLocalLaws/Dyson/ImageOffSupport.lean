import AnisotropicLocalLaws.Dyson.RealBranch
import AnisotropicLocalLaws.Dyson.SupportData
import AnisotropicLocalLaws.Edge.SupportNearEdge

/-! # Images of admissible parameters lie outside the support

`notMem_support_of_im_le` excludes support using a local linear imaginary-part bound.
`analyticAt_of_mem_admD` proves analyticity of the scalar transforms on the admissible domain.
`xReal_notMem_support` excludes the image of every positive-derivative admissible parameter.
`halfline_notMem_support` applies this exclusion to a left half-line. This is one
direction of the description of the support in H. Li (2025), Theorem 4.1 and Proposition 4.4,
proved here directly.
-/

open MeasureTheory Filter Set Topology Metric
open scoped Matrix Matrix.Norms.L2Operator BigOperators ComplexConjugate
open AnisotropicLocalLaws.StieltjesTransform (stieltjes)

namespace AnisotropicLocalLaws

/-- Stieltjes inversion: a linear bound of the imaginary part near `E` excludes `E` from the
support. -/
theorem notMem_support_of_im_le {F : Measure ℝ} [IsFiniteMeasure F] {E r η0 C : ℝ} (hr : 0 < r)
    (hη0 : 0 < η0) (hC : 0 ≤ C)
    (h : ∀ x ∈ Ioo (E - r) (E + r), ∀ η : ℝ, 0 < η → η < η0 →
      0 ≤ (stieltjes F ((x : ℂ) + (η : ℂ) * Complex.I)).im ∧
        (stieltjes F ((x : ℂ) + (η : ℂ) * Complex.I)).im ≤ C * η) :
    E ∉ F.support := by
  intro hmem
  have hev : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ), 0 < η ∧ η < η0 := by
    filter_upwards [Ioo_mem_nhdsGT hη0] with η hη using hη
  have hdens := Density.stieltjes_density F (E - r) (E + r) (fun _ => 0)
    (fun x hx => by
      rw [mul_zero]
      have hlim : Tendsto (fun η : ℝ => C * η) (𝓝[>] 0) (𝓝 0) := by
        have h1 : Tendsto (fun η : ℝ => C * η) (𝓝 0) (𝓝 (C * 0)) :=
          (continuous_const.mul continuous_id).tendsto 0
        rw [mul_zero] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
      · filter_upwards [hev] with η hη using (h x hx η hη.1 hη.2).1
      · filter_upwards [hev] with η hη using (h x hx η hη.1 hη.2).2)
    (fun a' b' ha' hb' => ⟨C * η0, by
      filter_upwards [hev] with η hη x hx
      obtain ⟨h1, h2⟩ := h x ⟨by linarith [hx.1], by linarith [hx.2]⟩ η hη.1 hη.2
      exact (abs_of_nonneg h1).le.trans (h2.trans (mul_le_mul_of_nonneg_left hη.2.le hC))⟩)
    (E - r / 2) (E + r / 2) (by linarith) (by linarith) (by linarith)
  rw [intervalIntegral.integral_zero, measureReal_eq_zero_iff] at hdens
  exact Measure.notMem_support_iff_exists.mpr
    ⟨_, Ioo_mem_nhds (by linarith) (by linarith), hdens⟩ hmem

section R3
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ}

/-- `m̃` and `z(·)` are analytic at the points of `𝒟`. -/
theorem analyticAt_of_mem_admD {h : ℝ} (hh : h ∈ admD B A) :
    AnalyticAt ℂ (mtC n B) (h : ℂ) ∧ AnalyticAt ℂ (zt B A) (h : ℂ) := by
  obtain ⟨h1, h2⟩ := mem_admD_iff.mp hh
  have c1 : Continuous fun w : ℂ => cx B + (0 - w) • (1 : Matrix p p ℂ) := by fun_prop
  have e1 : ∀ᶠ w : ℂ in 𝓝 (h : ℂ), IsUnit (cx B + (0 - w) • (1 : Matrix p p ℂ)) :=
    c1.continuousAt.eventually_mem (Units.isOpen.mem_nhds h1)
  have d1 : ∀ᶠ w : ℂ in 𝓝 (h : ℂ), DifferentiableAt ℂ (mtC n B) w := by
    filter_upwards [e1] with w hw using (extMtC_hasDerivAt (n := n) B hw).differentiableAt
  have a1 := Complex.analyticAt_iff_eventually_differentiableAt.mpr d1
  have c2 : ContinuousAt (fun w : ℂ => 1 + mtC n B w • cx A) (h : ℂ) :=
    continuousAt_const.add (a1.continuousAt.smul continuousAt_const)
  have e2 : ∀ᶠ w : ℂ in 𝓝 (h : ℂ), IsUnit (1 + mtC n B w • cx A) :=
    c2.eventually_mem (Units.isOpen.mem_nhds h2)
  refine ⟨a1, Complex.analyticAt_iff_eventually_differentiableAt.mpr ?_⟩
  filter_upwards [d1, e2] with w hw1 hw2
  exact differentiableAt_id.add ((phi_hasDerivAt A hw2).differentiableAt.comp w hw1)

/-- The image of an admissible real parameter with positive Dyson derivative lies
outside the deterministic support. -/
theorem xReal_notMem_support [Nonempty p] [Nonempty n] (hB : Bᵀ = B) (hA : Aᵀ = A) {h : ℝ}
    (hh : h ∈ DomPlus B A) : xReal B A h ∉ (detLaw B A).support := by
  obtain ⟨hadm, hder⟩ := hh
  obtain ⟨s, hs, -⟩ := extZC_hasDerivAt hB hA hadm
  rw [(xReal_hasDerivAt hs).deriv] at hder
  obtain ⟨am, az⟩ := analyticAt_of_mem_admD hadm
  have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast hder.ne'
  have hzs : HasStrictDerivAt (zt B A) (s : ℂ) (h : ℂ) := by
    have h1 := az.hasStrictDerivAt
    rwa [show deriv (zt B A) (h : ℂ) = s from hs.deriv] at h1
  set E := xReal B A h with hE
  have hzE : zt B A (h : ℂ) = (E : ℂ) := extZC_ofReal B A h
  set g := hzs.localInverse (zt B A) (s : ℂ) (h : ℂ) hs0 with hg
  have hgr : ∀ᶠ w in 𝓝 (E : ℂ), zt B A (g w) = w := by
    rw [← hzE]; exact hzs.eventually_right_inverse hs0
  have hgE : g (E : ℂ) = h := by
    rw [← hzE]; exact (hzs.hasStrictFDerivAt_equiv hs0).localInverse_apply_image
  have hgc : ContinuousAt g (E : ℂ) := by
    have := (hzs.to_localInverse hs0).hasDerivAt.continuousAt
    rwa [hzE] at this
  have hpair : Tendsto (fun w => (g w, conj (g w))) (𝓝 (E : ℂ)) (𝓝 ((h : ℂ), (h : ℂ))) := by
    have h1 : Tendsto g (𝓝 (E : ℂ)) (𝓝 (h : ℂ)) := by simpa [hgE] using hgc.tendsto
    have h2 := (Complex.continuous_conj.tendsto (h : ℂ)).comp h1
    rw [Complex.conj_ofReal] at h2
    exact h1.prodMk_nhds h2
  have b1 := hpair.eventually (hzs.hasStrictFDerivAt.isLittleO.def (half_pos hder))
  obtain ⟨K, hK0, hK⟩ := am.hasStrictDerivAt.hasStrictFDerivAt.isBigO_sub.exists_pos
  have b2 := hpair.eventually hK.bound
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hgr.and (b1.and b2))
  set y : ℝ := (Fintype.card p : ℝ) / Fintype.card n with hy
  have hy0 : 0 < y := by
    have h1 : (0 : ℝ) < Fintype.card p := by exact_mod_cast Fintype.card_pos
    have h2 : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
    positivity
  refine notMem_support_of_im_le (r := δ / 2) (η0 := δ / 2) (C := K * (2 / s) / y) (by positivity)
    (by positivity) (by positivity) fun x hx η hη hη1 => ?_
  obtain ⟨p1, p2, p3⟩ := edge_point x η
  set w : ℂ := (x : ℂ) + (η : ℂ) * Complex.I with hw
  have hwb : w ∈ ball (E : ℂ) δ := by
    rw [mem_ball, dist_eq_norm]
    refine (p3 E hη).trans_lt ?_
    have : |x - E| < δ / 2 := abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    linarith
  obtain ⟨q1, q2, q3⟩ := hball w hwb
  have hsub : ∀ u : ℂ, ‖u - conj u‖ = 2 * |u.im| := fun u => by
    rw [Complex.sub_conj]; simp
  have q2' : |η - s * (g w).im| ≤ s / 2 * |(g w).im| := by
    have e1 : zt B A (g w) - zt B A (conj (g w)) - (g w - conj (g w)) * (s : ℂ) =
        ((2 * (η - s * (g w).im) : ℝ) : ℂ) * Complex.I := by
      rw [(zt_conj hB hA (g w)).2, q1, Complex.sub_conj, Complex.sub_conj, p2]; push_cast; ring
    have q2a : ‖zt B A (g w) - zt B A (conj (g w)) - (g w - conj (g w)) * (s : ℂ)‖ ≤
        s / 2 * ‖g w - conj (g w)‖ := by simpa using q2
    rw [e1, hsub, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (two_pos : (0 : ℝ) < 2)] at q2a
    linarith
  have himg : 0 < (g w).im := by
    by_contra hc
    rw [not_lt] at hc
    rw [abs_of_nonpos hc] at q2'
    have := le_abs_self (η - s * (g w).im)
    nlinarith
  have himg2 : (g w).im ≤ 2 / s * η := by
    rw [abs_of_pos himg] at q2'
    have := neg_abs_le (η - s * (g w).im)
    rw [div_mul_eq_mul_div, le_div_iff₀ hder]
    nlinarith
  have q3' : |(mtC n B (g w)).im| ≤ K * (g w).im := by
    have q3a : ‖mtC n B (g w) - mtC n B (conj (g w))‖ ≤ K * ‖g w - conj (g w)‖ := q3
    rw [(zt_conj hB hA (g w)).1, hsub, hsub, abs_of_pos himg] at q3a
    linarith
  have hwim : 0 < w.im := by rw [p2]; exact hη
  have hid := (edge_identify hB hA himg hwim q1).1
  have hrep : (mdet B A w).im = y * (stieltjes (detLaw B A) w).im := by
    rw [mdet_rep hB hA w hwim, Complex.im_ofReal_mul]
  have hpos := (mdet_spec hB hA hwim).1
  rw [hrep] at hpos
  refine ⟨(pos_of_mul_pos_right hpos hy0.le).le, ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ hy0, mul_comm _ y, ← hrep, hid]
  calc (mtC n B (g w)).im ≤ K * (g w).im := (le_abs_self _).trans q3'
    _ ≤ K * (2 / s * η) := mul_le_mul_of_nonneg_left himg2 hK0.le
    _ = _ := by ring

/-- If `(-∞, h₀]` lies in the positive-derivative domain and x tends to negative
infinity there, then every `E ≤ x(h₀)` lies outside the deterministic support. -/
theorem halfline_notMem_support [Nonempty p] [Nonempty n] (hB : Bᵀ = B) (hA : Aᵀ = A) {h₀ : ℝ}
    (hD : Iic h₀ ⊆ DomPlus B A) (hlim : Tendsto (xReal B A) atBot atBot) {E : ℝ}
    (hE : E ≤ xReal B A h₀) : E ∉ (detLaw B A).support := by
  obtain ⟨h₁, h1E, h1h⟩ := ((hlim.eventually_le_atBot E).and (eventually_le_atBot h₀)).exists
  have hc : ContinuousOn (xReal B A) (Icc h₁ h₀) := fun h hh =>
    (differentiableAt_of_deriv_ne_zero (hD hh.2).2.ne').continuousAt.continuousWithinAt
  obtain ⟨h, hh, rfl⟩ := intermediate_value_Icc h1h hc ⟨h1E, hE⟩
  exact xReal_notMem_support hB hA (hD hh.2)

end R3

end AnisotropicLocalLaws
