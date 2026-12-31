import AnisotropicLocalLaws.Dyson.ImaginaryPartCriterion
import AnisotropicLocalLaws.Edge.NearEdge

/-! # The support side of a regular edge

`IsSpecMeasure` represents the deterministic scalar function by a probability measure.
`EdgeData.step5` identifies the local support side from the sign of curvature.
`EdgeData.right_end` and `EdgeData.left_end` determine this sign from adjacent gaps.
-/


open Metric Set MeasureTheory Filter
open scoped Matrix Matrix.Norms.L2Operator BigOperators Topology ComplexConjugate

namespace AnisotropicLocalLaws

open Density (stieltjes)

section Matrix
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ} {τ₀ τ e he : ℝ} {F : Measure ℝ}

/-- `F` is the probability measure with `m(z) = y ∫ (t - z)⁻¹ F(dt)`, `y = p/n`. -/
structure IsSpecMeasure (B : Matrix p p ℝ) (A : Matrix n n ℝ) (F : Measure ℝ) : Prop where
  prob : IsProbabilityMeasure F
  rep : ∀ z : ℂ, 0 < z.im →
    mdet B A z = (((Fintype.card p : ℝ) / Fintype.card n : ℝ) : ℂ) * stieltjes F z

/-- The deterministic scalar function of real symmetric matrices has a probability
measure representation. -/
theorem exists_specMeasure [Nonempty p] [Nonempty n] (hBs : Bᵀ = B) (hAs : Aᵀ = A) :
    ∃ F : Measure ℝ, IsSpecMeasure B A F := by
  have hB : (cx B).IsHermitian := real_symmetric_matrix_hermitian B hBs
  have hA : (cx A).IsHermitian := real_symmetric_matrix_hermitian A hAs
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  obtain ⟨s1, μ, R, hμ, hR, hs⟩ :=
    DysonExistence.globalDysonExistence (v := hB.eigenvalues) (d := hA.eigenvalues) hN
  refine ⟨μ, hμ, fun z hz => ?_⟩
  obtain ⟨h1, h2⟩ := hs z hz
  have hy : (0 : ℝ) < (Fintype.card p : ℝ) / Fintype.card n := by
    have : (0 : ℝ) < Fintype.card p := by exact_mod_cast Fintype.card_pos
    positivity
  have him : 0 < (s1 z).im := by
    rw [h2, Complex.im_ofReal_mul]
    exact mul_pos hy (Denominators.stieltjes_im_pos μ hR hz)
  have hd : ∀ i, 1 + (hA.eigenvalues i : ℂ) * s1 z ≠ 0 := fun i => one_add_real_mul_ne him _
  have hsol : SolvesDyson B A z (s1 z) := by
    refine (solvesDyson_iff hBs hAs hz him).mpr ⟨hd, fun j h0 => ?_, h1⟩
    have h3 := im_sub_phi_pos hAs hz him
    rw [phi_eq_cQA hA him] at h3
    have h4 := congrArg Complex.im h0
    rw [Complex.sub_im, Complex.ofReal_im, Complex.zero_im] at h4
    linarith
  rw [(existsUnique_solvesDyson hBs hAs hz).unique (mdet_spec hBs hAs hz) hsol]
  exact h2

/-- Off the support, `Im ∫ (t - E - iη)⁻¹ F(dt) ≤ C η`. -/
theorem stieltjes_im_le_of_notMem [IsProbabilityMeasure F] {E : ℝ} (hE : E ∉ F.support) :
    ∃ C : ℝ, 0 < C ∧ ∀ η : ℝ, 0 < η → (stieltjes F ((E : ℂ) + (η : ℂ) * Complex.I)).im ≤ C * η := by
  obtain ⟨U, hU, hU0⟩ := Measure.notMem_support_iff_exists.mp hE
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨1 / r ^ 2, by positivity, fun η hη => ?_⟩
  rw [Density.stieltjes_im F E η hη]
  have hae : ∀ᵐ t ∂F, ‖η / ((t - E) ^ 2 + η ^ 2)‖ ≤ 1 / r ^ 2 * η := by
    have h0 : ∀ᵐ t ∂F, t ∉ ball E r := measure_eq_zero_iff_ae_notMem.mp (measure_mono_null hrU hU0)
    filter_upwards [h0] with t ht
    rw [mem_ball, Real.dist_eq, not_lt] at ht
    have h1 : r ^ 2 ≤ (t - E) ^ 2 := by rw [← sq_abs (t - E)]; exact pow_le_pow_left₀ hr.le ht 2
    rw [Real.norm_of_nonneg (by positivity), one_div_mul_eq_div]
    exact div_le_div_of_nonneg_left hη.le (by positivity) (by nlinarith [sq_nonneg η])
  have := norm_integral_le_of_norm_le_const hae
  rw [probReal_univ, mul_one] at this
  exact (le_abs_self _).trans this

theorem edge_point (E η : ℝ) :
    ((E : ℂ) + (η : ℂ) * Complex.I).re = E ∧ ((E : ℂ) + (η : ℂ) * Complex.I).im = η ∧
      ∀ e : ℝ, 0 < η → ‖(E : ℂ) + (η : ℂ) * Complex.I - e‖ ≤ |E - e| + η := by
  refine ⟨by simp, by simp, fun e hη => ?_⟩
  have h1 : (E : ℂ) + (η : ℂ) * Complex.I - e = ((E - e : ℝ) : ℂ) + (η : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
    Real.norm_of_nonneg hη.le]

/-- Within twice the edge radius, support membership is equivalent to a nonpositive
product of curvature and displacement from the edge. -/
theorem EdgeData.step5 (H : EdgeData B A τ₀ τ e he) (hF : IsSpecMeasure B A F) {E : ℝ}
    (hE : |E - e| < 2 * edgeTau τ₀ τ) :
    E ∈ F.support ↔ deriv (deriv (xtilde B A)) he * (E - e) ≤ 0 := by
  have := hF.prob
  obtain ⟨hp, hn⟩ := H.nonempty
  set a := deriv (deriv (xtilde B A)) he with ha
  set y : ℝ := (Fintype.card p : ℝ) / Fintype.card n with hy
  have hy0 : 0 < y := H.tau0_pos.trans_le H.aspect_low
  have hrep : ∀ x η : ℝ, 0 < η → (mdet B A ((x : ℂ) + (η : ℂ) * Complex.I)).im =
      y * (stieltjes F ((x : ℂ) + (η : ℂ) * Complex.I)).im := fun x η hη => by
    rw [hF.rep _ (by rw [(edge_point x η).2.1]; exact hη), Complex.im_ofReal_mul]
  constructor
  · -- off the support side `F` vanishes near `E`
    intro hmem
    by_contra hside
    rw [not_le] at hside
    set c := edgeAup τ₀ τ * edgeUp τ / y with hc
    have hc0 : 0 < c := by
      have h1 := edgeAup_pos H.tau0_pos H.tau_pos
      have h2 := edgeUp_pos H.tau_pos
      positivity
    -- the bound `Im S(x + iη) ≤ c √η`
    have hkey : ∀ x η : ℝ, 0 < η → 0 ≤ a * (x - e) → |x - e| + η < 2 * edgeTau τ₀ τ →
        0 ≤ (stieltjes F ((x : ℂ) + (η : ℂ) * Complex.I)).im ∧
          (stieltjes F ((x : ℂ) + (η : ℂ) * Complex.I)).im ≤ c * √η := by
      intro x η hη hx hxη
      obtain ⟨p1, p2, p3⟩ := edge_point x η
      have hz : 0 < ((x : ℂ) + (η : ℂ) * Complex.I).im := by rw [p2]; exact hη
      obtain ⟨-, -, -, -, b5, -, b7⟩ := H.step4 hz ((p3 e hη).trans_lt hxη)
      rw [p1, p2] at b5
      have h1 := (b5 hx).2
      have hq : √η ≤ √(|x - e| + η) := Real.sqrt_le_sqrt (by linarith [abs_nonneg (x - e)])
      have hq0 : 0 < √η := Real.sqrt_pos.mpr hη
      have h2 : η / √(|x - e| + η) ≤ √η := by
        rw [div_le_iff₀ (hq0.trans_le hq)]
        calc η = √η * √η := (Real.mul_self_sqrt hη.le).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left hq hq0.le
      have hpos : 0 < (mdet B A ((x : ℂ) + (η : ℂ) * Complex.I)).im :=
        (mdet_spec H.symm_B H.symm_A hz).1
      rw [hrep x η hη] at b7 hpos
      refine ⟨(pos_of_mul_pos_right hpos hy0.le).le, ?_⟩
      have h3 : y * (stieltjes F ((x : ℂ) + (η : ℂ) * Complex.I)).im ≤
          edgeAup τ₀ τ * (edgeUp τ * √η) :=
        b7.trans (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2
          (edgeUp_pos H.tau_pos).le)) (edgeAup_pos H.tau0_pos H.tau_pos).le)
      rw [hc, div_mul_eq_mul_div, le_div_iff₀ hy0]
      linarith
    -- an interval around `E` on the same side
    have hopen : IsOpen {x : ℝ | 0 < a * (x - e) ∧ |x - e| < (|E - e| + 2 * edgeTau τ₀ τ) / 2} := by
      have c1 : Continuous fun x : ℝ => a * (x - e) := by fun_prop
      have c2 : Continuous fun x : ℝ => |x - e| := by fun_prop
      exact (isOpen_lt continuous_const c1).inter (isOpen_lt c2 continuous_const)
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hopen E ⟨hside, by linarith⟩
    set η0 := (2 * edgeTau τ₀ τ - |E - e|) / 2 with hη0
    have hη0p : 0 < η0 := by rw [hη0]; linarith
    have hball : ∀ x ∈ Ioo (E - r) (E + r), ∀ η : ℝ, 0 < η → η < η0 →
        0 ≤ (stieltjes F ((x : ℂ) + (η : ℂ) * Complex.I)).im ∧
          (stieltjes F ((x : ℂ) + (η : ℂ) * Complex.I)).im ≤ c * √η := by
      intro x hx η hη hη1
      obtain ⟨h1, h2⟩ := hrU (show x ∈ ball E r by rwa [Real.ball_eq_Ioo])
      exact hkey x η hη h1.le (by rw [hη0] at hη1; linarith)
    have hev : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ), 0 < η ∧ η < η0 := by
      filter_upwards [Ioo_mem_nhdsGT hη0p] with η hη using hη
    have hdens := Density.stieltjes_density F (E - r) (E + r) (fun _ => 0)
      (fun x hx => by
        rw [mul_zero]
        have hlim : Tendsto (fun η : ℝ => c * √η) (𝓝[>] 0) (𝓝 0) := by
          have : ContinuousAt (fun η : ℝ => c * √η) 0 := by fun_prop
          have h1 := this.tendsto
          rw [Real.sqrt_zero, mul_zero] at h1
          exact h1.mono_left nhdsWithin_le_nhds
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
        · filter_upwards [hev] with η hη using (hball x hx η hη.1 hη.2).1
        · filter_upwards [hev] with η hη using (hball x hx η hη.1 hη.2).2)
      (fun a' b' ha' hb' => ⟨c * √η0, by
        filter_upwards [hev] with η hη x hx
        obtain ⟨h1, h2⟩ := hball x ⟨by linarith [hx.1], by linarith [hx.2]⟩ η hη.1 hη.2
        rw [abs_of_nonneg h1]
        exact h2.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hη.2.le) hc0.le)⟩)
      (E - r / 2) (E + r / 2) (by linarith) (by linarith) (by linarith)
    rw [intervalIntegral.integral_zero, measureReal_eq_zero_iff] at hdens
    exact Measure.notMem_support_iff_exists.mpr
      ⟨_, Ioo_mem_nhds (by linarith) (by linarith), hdens⟩ hmem
  · -- on the support side `Im m(E + iη) ≥ c √η`
    intro hside
    by_contra hmem
    obtain ⟨C, hC, hb⟩ := stieltjes_im_le_of_notMem hmem
    set c := edgeAlo τ₀ * edgeLow τ₀ τ with hc
    have hc0 : 0 < c := mul_pos (edgeAlo_pos H.tau0_pos) (edgeLow_pos H.tau0_pos H.tau_pos)
    set η := min ((2 * edgeTau τ₀ τ - |E - e|) / 2) ((c / (2 * (y * C))) ^ 2) with hη
    have hηp : 0 < η := lt_min (by linarith) (by positivity)
    obtain ⟨p1, p2, p3⟩ := edge_point E η
    have hz : 0 < ((E : ℂ) + (η : ℂ) * Complex.I).im := by rw [p2]; exact hηp
    have hη1 : η ≤ (2 * edgeTau τ₀ τ - |E - e|) / 2 := min_le_left _ _
    obtain ⟨-, -, -, b4, -, b6, -⟩ := H.step4 hz ((p3 e hηp).trans_lt (by linarith))
    rw [p1, p2] at b4
    have h1 := (b4 hside).1
    have hq : √η ≤ √(|E - e| + η) := Real.sqrt_le_sqrt (by linarith [abs_nonneg (E - e)])
    have hq0 : 0 < √η := Real.sqrt_pos.mpr hηp
    rw [hrep E η hηp] at b6
    have h2 : c * √η ≤ y * (C * η) := by
      calc c * √η = edgeAlo τ₀ * (edgeLow τ₀ τ * √η) := by rw [hc]; ring
        _ ≤ edgeAlo τ₀ * (edgeLow τ₀ τ * √(|E - e| + η)) := by
          have h3 := (edgeAlo_pos H.tau0_pos).le
          have h4 := (edgeLow_pos H.tau0_pos H.tau_pos).le
          gcongr
        _ ≤ _ := (mul_le_mul_of_nonneg_left h1 (edgeAlo_pos H.tau0_pos).le).trans b6
        _ ≤ _ := mul_le_mul_of_nonneg_left (hb η hηp) hy0.le
    have h5 : √η ≤ c / (2 * (y * C)) := by
      rw [← Real.sqrt_sq (show 0 ≤ c / (2 * (y * C)) by positivity)]
      exact Real.sqrt_le_sqrt (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h5
    have h6 : y * (C * η) = (√η * (y * C)) * √η := by
      nth_rewrite 1 [← Real.mul_self_sqrt hηp.le]; ring
    rw [h6] at h2
    have h7 := le_of_mul_le_mul_right h2 hq0
    linarith

/-- If the points just to the right of `e` are not in `supp F` (`e` is a right end), then
`x''(hₑ) > 0` and the support side of `e` is `E ≤ e`. -/
theorem EdgeData.right_end (H : EdgeData B A τ₀ τ e he) (hF : IsSpecMeasure B A F) {δ : ℝ}
    (hδ : 0 < δ) (hgap : ∀ t ∈ Ioo e (e + δ), t ∉ F.support) :
    0 < deriv (deriv (xtilde B A)) he ∧
      ∀ E : ℝ, |E - e| ≤ edgeTau τ₀ τ → (E ∈ F.support ↔ E ≤ e) := by
  have hT := edgeTau_pos H.tau0_pos H.tau_pos
  set t := min (δ / 2) (edgeTau τ₀ τ) with ht
  have ht0 : 0 < t := lt_min (by positivity) hT
  have ht1 : t ≤ δ / 2 := min_le_left _ _
  have ht2 : t ≤ edgeTau τ₀ τ := min_le_right _ _
  have h1 := hgap (e + t) ⟨by linarith, by linarith⟩
  rw [H.step5 hF (by rw [add_sub_cancel_left, abs_of_pos ht0]; linarith), add_sub_cancel_left,
    not_le] at h1
  have ha := pos_of_mul_pos_left h1 ht0.le
  refine ⟨ha, fun E hE => ?_⟩
  rw [H.step5 hF (by linarith)]
  constructor
  · intro h; by_contra hc; rw [not_le] at hc
    linarith [mul_pos ha (sub_pos.mpr hc)]
  · intro h; exact mul_nonpos_of_nonneg_of_nonpos ha.le (by linarith)

/-- If the points just to the left of `e` are not in `supp F` (`e` is a left end), then
`x''(hₑ) < 0` and the support side of `e` is `E ≥ e`. -/
theorem EdgeData.left_end (H : EdgeData B A τ₀ τ e he) (hF : IsSpecMeasure B A F) {δ : ℝ}
    (hδ : 0 < δ) (hgap : ∀ t ∈ Ioo (e - δ) e, t ∉ F.support) :
    deriv (deriv (xtilde B A)) he < 0 ∧
      ∀ E : ℝ, |E - e| ≤ edgeTau τ₀ τ → (E ∈ F.support ↔ e ≤ E) := by
  have hT := edgeTau_pos H.tau0_pos H.tau_pos
  set t := min (δ / 2) (edgeTau τ₀ τ) with ht
  have ht0 : 0 < t := lt_min (by positivity) hT
  have ht1 : t ≤ δ / 2 := min_le_left _ _
  have ht2 : t ≤ edgeTau τ₀ τ := min_le_right _ _
  have h1 := hgap (e - t) ⟨by linarith, by linarith⟩
  have e1 : e - t - e = -t := by ring
  rw [H.step5 hF (by rw [e1, abs_neg, abs_of_pos ht0]; linarith), e1, not_le] at h1
  have ha : deriv (deriv (xtilde B A)) he < 0 := by nlinarith
  refine ⟨ha, fun E hE => ?_⟩
  rw [H.step5 hF (by linarith)]
  constructor
  · intro h; by_contra hc; rw [not_le] at hc
    linarith [mul_pos_of_neg_of_neg ha (sub_neg.mpr hc)]
  · intro h; exact mul_nonpos_of_nonpos_of_nonneg ha.le (by linarith)

end Matrix

end AnisotropicLocalLaws
