import AnisotropicLocalLaws.Dyson.ScalarBounds

/-! # Boundary limits of scalar Dyson solutions

`zS` is the inverse scalar Dyson map, and `IsSol` describes its continuous solutions.
`tendsto_of_local_inverse` gives a limit criterion for a continuous inverse on a convex set.
`IsSol.exists_tendsto` gives boundary limits of a locally bounded Dyson solution
and its transformed parameter, with nonvanishing limiting denominators.
-/

open Set Filter Topology

noncomputable section

namespace AnisotropicLocalLaws

open AnisotropicLocalLaws.EdgeCoefficients (cQA cBeta)
open AnisotropicLocalLaws.EdgeBranch (pC)
open AnisotropicLocalLaws.Denominators (im_pC)

variable {κ ι : Type*} {N : ℝ} {v : ι → ℝ} {d : κ → ℝ}

/-! ### A limit from a local inverse -/

/-- Let `f` be continuous on a convex set `U` with `g (f z) = z` there, and let `f` take
values in a compact set near a point `x₀` of the closure of `U`.  If `g` is analytic and not
locally constant equal to `x₀` at every limit point of `f` at `x₀`, then `f` has a limit at
`x₀` within `U`. -/
theorem tendsto_of_local_inverse {f g : ℂ → ℂ} {x₀ : ℂ} {U K : Set ℂ} (hU : Convex ℝ U)
    (hne : (𝓝[U] x₀).NeBot) (hf : ContinuousOn f U) (hgf : ∀ z ∈ U, g (f z) = z)
    (hK : IsCompact K) (hfK : ∀ᶠ z in 𝓝[U] x₀, f z ∈ K)
    (hloc : ∀ (c : ℂ) (G : Ultrafilter ℂ), (G : Filter ℂ) ≤ 𝓝[U] x₀ → Tendsto f G (𝓝 c) →
      AnalyticAt ℂ g c ∧ ¬∀ᶠ y in 𝓝 c, g y = x₀) :
    ∃ c, Tendsto f (𝓝[U] x₀) (𝓝 c) := by
  have := hne
  have hlim : ∀ G : Ultrafilter ℂ, (G : Filter ℂ) ≤ 𝓝[U] x₀ → ∃ c, Tendsto f G (𝓝 c) := by
    intro G hG
    have h1 : K ∈ G.map f := Ultrafilter.mem_map.mpr (hG hfK)
    obtain ⟨c, -, hc⟩ := hK.ultrafilter_le_nhds' (G.map f) h1
    rw [Ultrafilter.coe_map] at hc
    exact ⟨c, hc⟩
  have hG0 : ((Ultrafilter.of (𝓝[U] x₀) : Ultrafilter ℂ) : Filter ℂ) ≤ 𝓝[U] x₀ :=
    Ultrafilter.of_le _
  obtain ⟨c0, hc0⟩ := hlim _ hG0
  refine ⟨c0, (tendsto_iff_ultrafilter f _ _).mpr fun G hG => ?_⟩
  obtain ⟨c, hc⟩ := hlim G hG
  by_cases hcc : c = c0
  · rw [← hcc]
    exact hc
  exfalso
  obtain ⟨han, hnc⟩ := hloc c0 _ hG0 hc0
  have hne' : ∀ᶠ y in 𝓝[≠] c0, g y ≠ x₀ :=
    (han.eventually_eq_or_eventually_ne analyticAt_const).resolve_left hnc
  have hcont : ∀ᶠ y in 𝓝 c0, ContinuousAt g y :=
    han.eventually_analyticAt.mono fun y hy => hy.continuousAt
  rw [eventually_nhdsWithin_iff] at hne'
  obtain ⟨r1, hr1, hball⟩ := Metric.eventually_nhds_iff.mp (hne'.and hcont)
  have hd : 0 < dist c c0 := dist_pos.mpr hcc
  have hm : 0 < min r1 (dist c c0) := lt_min hr1 hd
  obtain ⟨r, hr0, hrr1, hrd⟩ : ∃ r : ℝ, 0 < r ∧ r < r1 ∧ r < dist c c0 :=
    ⟨min r1 (dist c c0) / 2, by linarith, by linarith [min_le_left r1 (dist c c0)],
      by linarith [min_le_right r1 (dist c c0)]⟩
  -- on the circle of radius `r` around `c0`, `g` is continuous and misses `x₀`
  have hgS : ContinuousOn g (Metric.sphere c0 r) := by
    intro y hy
    have hy' : dist y c0 < r1 := by
      rw [Metric.mem_sphere.mp hy]
      exact hrr1
    exact (hball hy').2.continuousWithinAt
  have hx₀S : x₀ ∉ g '' Metric.sphere c0 r := by
    rintro ⟨y, hy, hgy⟩
    have hyd : dist y c0 = r := Metric.mem_sphere.mp hy
    have hy' : dist y c0 < r1 := by
      rw [hyd]
      exact hrr1
    have hyne : y ∈ ({c0} : Set ℂ)ᶜ := Set.mem_compl fun h => by
      rw [Set.mem_singleton_iff] at h
      rw [h, dist_self] at hyd
      linarith
    exact (hball hy').1 hyne hgy
  have hopen : (g '' Metric.sphere c0 r)ᶜ ∈ 𝓝 x₀ :=
    ((isCompact_sphere c0 r).image_of_continuousOn hgS).isClosed.isOpen_compl.mem_nhds hx₀S
  obtain ⟨η0, hη0, hη0sub⟩ := Metric.mem_nhds_iff.mp hopen
  -- a connected piece of `U` near `x₀`, with points of both ultrafilters
  have hD : IsPreconnected (U ∩ Metric.ball x₀ η0) :=
    (hU.inter (convex_ball x₀ η0)).isPreconnected
  have hDmem : U ∩ Metric.ball x₀ η0 ∈ 𝓝[U] x₀ :=
    Filter.inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x₀ hη0))
  have hev1 := Metric.tendsto_nhds.mp hc0 r hr0
  have hev2 := Metric.tendsto_nhds.mp hc (dist c c0 - r) (by linarith)
  have hmem1 : ∀ᶠ z in ((Ultrafilter.of (𝓝[U] x₀) : Ultrafilter ℂ) : Filter ℂ),
      z ∈ U ∩ Metric.ball x₀ η0 := hG0 hDmem
  have hmem2 : ∀ᶠ z in (G : Filter ℂ), z ∈ U ∩ Metric.ball x₀ η0 := hG hDmem
  obtain ⟨z1, hz1D, hz1⟩ := (hmem1.and hev1).exists
  obtain ⟨z2, hz2D, hz2⟩ := (hmem2.and hev2).exists
  have hφ : ContinuousOn (fun z => ‖f z - c0‖) (U ∩ Metric.ball x₀ η0) :=
    ((hf.mono Set.inter_subset_left).sub continuousOn_const).norm
  have hz1' : ‖f z1 - c0‖ < r := by rwa [dist_eq_norm] at hz1
  have hr_mem : r ∈ Set.Icc ‖f z1 - c0‖ ‖f z2 - c0‖ := by
    refine ⟨hz1'.le, ?_⟩
    have h4 := norm_sub_le (f z2 - c0) (f z2 - c)
    rw [sub_sub_sub_cancel_left] at h4
    rw [dist_eq_norm, dist_eq_norm] at hz2
    linarith
  obtain ⟨z3, hz3D, hz3⟩ := hD.intermediate_value hz1D hz2D hφ hr_mem
  have hz3' : ‖f z3 - c0‖ = r := hz3
  exact absurd (show z3 ∈ g '' Metric.sphere c0 r from
    ⟨f z3, mem_sphere_iff_norm.mpr hz3', hgf z3 hz3D.1⟩) (hη0sub hz3D.2)

/-! ### The function `z(h) = h + q_A(P_B(h))` -/

/-- The inverse Dyson map `z(h) = h + q_A(P_B(h))`. -/
def zS [Fintype κ] [Fintype ι] (N : ℝ) (v : ι → ℝ) (d : κ → ℝ) (h : ℂ) : ℂ :=
  h + cQA N d (pC N v h)

/-- `Im P_B(h) > 0` for `Im h > 0`. -/
theorem pC_im_pos [Fintype ι] [Nonempty ι] (hN : 0 < N) (v : ι → ℝ) {h : ℂ} (hh : 0 < h.im) :
    0 < (pC N v h).im := by
  rw [im_pC]
  have hne : ∀ j, (v j : ℂ) - h ≠ 0 := fun j h0 => by
    have h1 := congrArg Complex.im h0
    simp at h1
    linarith
  obtain ⟨j⟩ := (inferInstance : Nonempty ι)
  have h1 : 0 < N⁻¹ * (1 / ‖(v j : ℂ) - h‖ ^ 2) := by
    have := norm_pos_iff.mpr (hne j)
    positivity
  have ha := DysonExistence.alphaT_ge (v := v) hN j h
  exact mul_pos (lt_of_lt_of_le h1 ha) hh

/-- The derivative of `z(h)` where the denominators do not vanish. -/
theorem zS_hasDerivAt [Fintype κ] [Fintype ι] {h : ℂ} (hh : ∀ j, (v j : ℂ) - h ≠ 0)
    (hu : ∀ i, 1 + (d i : ℂ) * pC N v h ≠ 0) :
    HasDerivAt (zS N v d)
      (1 + -cBeta N d (pC N v h) * ((N : ℂ)⁻¹ * ∑ j, (((v j : ℂ) - h) ^ 2)⁻¹)) h := by
  have h1 := EdgeBranch.pC_hasDerivAt N v hh
  have h2 := EdgeCoefficients.hasDerivAt_cQA N d hu
  exact (hasDerivAt_id h).add (h2.comp h h1)

/-- `z(h)` is analytic where the denominators do not vanish. -/
theorem analyticAt_zS [Fintype κ] [Fintype ι] {c : ℂ} (hc : ∀ j, (v j : ℂ) - c ≠ 0)
    (hu : ∀ i, 1 + (d i : ℂ) * pC N v c ≠ 0) : AnalyticAt ℂ (zS N v d) c := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  have hpc : ContinuousAt (pC N v) c := (EdgeBranch.pC_hasDerivAt N v hc).continuousAt
  have h1 : ∀ᶠ z in 𝓝 c, ∀ j, (v j : ℂ) - z ≠ 0 :=
    Filter.eventually_all.mpr fun j =>
      (continuousAt_const.sub continuousAt_id).eventually_ne (hc j)
  have h2 : ∀ᶠ z in 𝓝 c, ∀ i, 1 + (d i : ℂ) * pC N v z ≠ 0 :=
    Filter.eventually_all.mpr fun i =>
      (continuousAt_const.add (continuousAt_const.mul hpc)).eventually_ne (hu i)
  filter_upwards [h1, h2] with z hz1 hz2
  exact (zS_hasDerivAt hz1 hz2).differentiableAt

/-- `z(h)` is analytic on the upper half-plane. -/
theorem analyticAt_zS_of_im_pos [Fintype κ] [Fintype ι] [Nonempty ι] (hN : 0 < N) {h : ℂ}
    (hh : 0 < h.im) : AnalyticAt ℂ (zS N v d) h := by
  have hne : ∀ j, (v j : ℂ) - h ≠ 0 := fun j h0 => by
    have h1 := congrArg Complex.im h0
    simp at h1
    linarith
  have hu := pC_im_pos hN v hh
  exact analyticAt_zS hne
    (Denominators.denominators_of_im hN v d (z := Complex.I) (by simp) hu).1

/-! ### Solutions on the upper half-plane -/

/-- `s` is a continuous solution of the scalar Dyson equation on the upper half-plane, with
`Im s > 0`. -/
structure IsSol [Fintype κ] [Fintype ι] (N : ℝ) (v : ι → ℝ) (d : κ → ℝ) (s : ℂ → ℂ) :
    Prop where
  /-- The equation holds at every point of the upper half-plane. -/
  sol : ∀ z : ℂ, 0 < z.im → SolAt N v d z (s z)
  /-- The solution is continuous on the upper half-plane. -/
  cont : ContinuousOn s {z : ℂ | 0 < z.im}

section IsSol

variable [Fintype κ] [Fintype ι] {s : ℂ → ℂ}

/-- `z(h(z)) = z` on the upper half-plane. -/
theorem IsSol.zS_apply (H : IsSol N v d s) {z : ℂ} (hz : 0 < z.im) :
    zS N v d (z - cQA N d (s z)) = z := by
  unfold zS
  rw [← (H.sol z hz).2]
  exact sub_add_cancel _ _

/-- `h(z) = z - q_A(s(z))` is continuous on the upper half-plane. -/
theorem IsSol.continuousOn_h (hN : 0 < N) (H : IsSol N v d s) :
    ContinuousOn (fun z => z - cQA N d (s z)) {z : ℂ | 0 < z.im} := by
  intro z hz
  have hp := ((H.sol z hz).den_ne hN hz).1
  have h1 : ContinuousAt (cQA N d) (s z) :=
    (EdgeCoefficients.hasDerivAt_cQA N d hp).continuousAt
  exact continuousWithinAt_id.sub (h1.comp_continuousWithinAt (H.cont z hz))

/-- The properties of a limit point `c` of `h(z)`, `z → E`, where `s` is bounded near `E`:
`Im c ≥ 0`, the denominators of `z(·)` do not vanish at `c`, `z(c) = E`, and `s` converges to
`P_B(c)` along the same filter. -/
theorem IsSol.cluster_props (hN : 0 < N) (H : IsSol N v d s) {E ε M : ℝ} (hε : 0 < ε)
    (hM : ∀ z : ℂ, 0 < z.im → ‖z - (E : ℂ)‖ < ε → ‖s z‖ ≤ M) {l : Filter ℂ} [l.NeBot]
    (hl : l ≤ 𝓝[{z : ℂ | 0 < z.im}] (E : ℂ)) {c : ℂ}
    (hc : Tendsto (fun z => z - cQA N d (s z)) l (𝓝 c)) :
    0 ≤ c.im ∧ (∀ j, (v j : ℂ) - c ≠ 0) ∧ (∀ i, 1 + (d i : ℂ) * pC N v c ≠ 0) ∧
      zS N v d c = (E : ℂ) ∧ Tendsto s l (𝓝 (pC N v c)) := by
  obtain ⟨g0, hg0, hgap⟩ := sol_gap hN v d M
  have hU : ∀ᶠ z in l, 0 < z.im := hl self_mem_nhdsWithin
  have hball : ∀ᶠ z in l, ‖z - (E : ℂ)‖ < ε := by
    have h1 : Metric.ball (E : ℂ) ε ∈ 𝓝[{z : ℂ | 0 < z.im}] (E : ℂ) :=
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hε)
    filter_upwards [hl h1] with z hz
    rwa [Metric.mem_ball, dist_eq_norm] at hz
  -- the limit point is away from the `v_j`
  have hb : ∀ j, g0 ≤ ‖(v j : ℂ) - c‖ := by
    intro j
    have ht : Tendsto (fun z => ‖(v j : ℂ) - (z - cQA N d (s z))‖) l (𝓝 ‖(v j : ℂ) - c‖) :=
      (tendsto_const_nhds.sub hc).norm
    refine ge_of_tendsto ht ?_
    filter_upwards [hU, hball] with z hz hzb
    exact hgap z (s z) hz (H.sol z hz) (hM z hz hzb) j
  have hb' : ∀ j, (v j : ℂ) - c ≠ 0 := fun j h0 => by
    have h1 := hb j
    rw [h0, norm_zero] at h1
    linarith
  -- `s` converges
  have hpc : ContinuousAt (pC N v) c := (EdgeBranch.pC_hasDerivAt N v hb').continuousAt
  have he : Tendsto s l (𝓝 (pC N v c)) := by
    have h1 : Tendsto (fun z => pC N v (z - cQA N d (s z))) l (𝓝 (pC N v c)) :=
      hpc.tendsto.comp hc
    refine h1.congr' ?_
    filter_upwards [hU] with z hz
    exact ((H.sol z hz).2).symm
  -- the denominators of `q_A` at the limit
  have hcc : ∀ i, 1 ≤ (1 + √(Fintype.card ι : ℝ)) * ‖1 + (d i : ℂ) * pC N v c‖ := by
    intro i
    have ht : Tendsto (fun z => (1 + √(Fintype.card ι : ℝ)) * ‖1 + (d i : ℂ) * s z‖) l
        (𝓝 ((1 + √(Fintype.card ι : ℝ)) * ‖1 + (d i : ℂ) * pC N v c‖)) :=
      ((tendsto_const_nhds.add (tendsto_const_nhds.mul he)).norm).const_mul _
    refine ge_of_tendsto ht ?_
    filter_upwards [hU] with z hz
    exact (H.sol z hz).one_le_mul_norm hN hz i
  have hc' : ∀ i, 1 + (d i : ℂ) * pC N v c ≠ 0 := fun i h0 => by
    have h1 := hcc i
    rw [h0, norm_zero, mul_zero] at h1
    linarith
  have ha : 0 ≤ c.im := by
    have ht : Tendsto (fun z => (z - cQA N d (s z)).im) l (𝓝 c.im) :=
      (Complex.continuous_im.tendsto c).comp hc
    refine ge_of_tendsto ht ?_
    filter_upwards [hU] with z hz
    exact ((H.sol z hz).im_pos hN hz).le
  have hd : zS N v d c = (E : ℂ) := by
    have hz : ContinuousAt (zS N v d) c := (analyticAt_zS hb' hc').continuousAt
    have h1 : Tendsto (fun z => zS N v d (z - cQA N d (s z))) l (𝓝 (zS N v d c)) :=
      hz.tendsto.comp hc
    have h2 : Tendsto (fun z : ℂ => z) l (𝓝 (E : ℂ)) :=
      tendsto_id'.mpr (hl.trans nhdsWithin_le_nhds)
    have h3 : (fun z => zS N v d (z - cQA N d (s z))) =ᶠ[l] fun z => z := by
      filter_upwards [hU] with z hz
      exact H.zS_apply hz
    exact tendsto_nhds_unique_of_eventuallyEq h1 h2 h3
  exact ⟨ha, hb', hc', hd, he⟩

/-- A Dyson solution bounded on a half-disc at E has limits for both `s(z)` and
`h(z) = z - q_A(s(z))` as z approaches E from the upper half-plane.
The limit c of h has nonnegative imaginary part, nonzero denominators, and `zS c = E`;
the limit of s is `P_B(c)`. -/
theorem IsSol.exists_tendsto [Nonempty ι] (hN : 0 < N) (H : IsSol N v d s) {E ε M : ℝ}
    (hε : 0 < ε) (hM : ∀ z : ℂ, 0 < z.im → ‖z - (E : ℂ)‖ < ε → ‖s z‖ ≤ M) :
    ∃ c : ℂ, 0 ≤ c.im ∧ (∀ j, (v j : ℂ) - c ≠ 0) ∧ (∀ i, 1 + (d i : ℂ) * pC N v c ≠ 0) ∧
      zS N v d c = (E : ℂ) ∧
      Tendsto (fun z => z - cQA N d (s z)) (𝓝[{z : ℂ | 0 < z.im}] (E : ℂ)) (𝓝 c) ∧
      Tendsto s (𝓝[{z : ℂ | 0 < z.im}] (E : ℂ)) (𝓝 (pC N v c)) := by
  have hne : (𝓝[{z : ℂ | 0 < z.im}] (E : ℂ)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, Complex.closure_setOfPred_lt_im]
    simp
  have := hne
  have hfK : ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] (E : ℂ), z - cQA N d (s z) ∈
      Metric.closedBall (E : ℂ) (ε + (1 + √(Fintype.card ι : ℝ)) * (N⁻¹ * ∑ i, |d i|)) := by
    have h1 : Metric.ball (E : ℂ) ε ∈ 𝓝[{z : ℂ | 0 < z.im}] (E : ℂ) :=
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hε)
    filter_upwards [self_mem_nhdsWithin, h1] with z hz hzb
    rw [Metric.mem_ball, dist_eq_norm] at hzb
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h2 := (H.sol z hz).norm_cQA_le hN hz
    calc ‖z - cQA N d (s z) - (E : ℂ)‖ = ‖(z - (E : ℂ)) - cQA N d (s z)‖ := by
          rw [sub_right_comm]
      _ ≤ ‖z - (E : ℂ)‖ + ‖cQA N d (s z)‖ := norm_sub_le _ _
      _ ≤ ε + (1 + √(Fintype.card ι : ℝ)) * (N⁻¹ * ∑ i, |d i|) := by linarith
  have hloc : ∀ (c : ℂ) (G : Ultrafilter ℂ), (G : Filter ℂ) ≤ 𝓝[{z : ℂ | 0 < z.im}] (E : ℂ) →
      Tendsto (fun z => z - cQA N d (s z)) G (𝓝 c) →
      AnalyticAt ℂ (zS N v d) c ∧ ¬∀ᶠ y in 𝓝 c, zS N v d y = (E : ℂ) := by
    intro c G hG hGc
    obtain ⟨ha, hb, hc', -, -⟩ := H.cluster_props hN hε hM hG hGc
    refine ⟨analyticAt_zS hb hc', fun hev => ?_⟩
    have hcl : c ∈ closure {z : ℂ | 0 < z.im} := by
      rw [Complex.closure_setOfPred_lt_im]
      exact ha
    obtain ⟨y0, hy0U, hy0⟩ :=
      ((mem_closure_iff_frequently.mp hcl).and_eventually hev.eventually_nhds).exists
    have han : AnalyticOnNhd ℂ (zS N v d) {z : ℂ | 0 < z.im} :=
      fun h hh => analyticAt_zS_of_im_pos hN hh
    have heq := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_halfSpace_im_gt 0).isPreconnected hy0U hy0
    have hI : (0 : ℝ) < Complex.I.im := by simp
    have h1 := heq ((H.sol Complex.I hI).im_pos hN hI)
    rw [H.zS_apply hI] at h1
    have h2 := congrArg Complex.im h1
    simp at h2
  obtain ⟨c, hc⟩ := tendsto_of_local_inverse (g := zS N v d) (convex_halfSpace_im_gt 0) hne
    (H.continuousOn_h hN) (fun z hz => H.zS_apply hz) (isCompact_closedBall _ _) hfK hloc
  obtain ⟨ha, hb, hc', hd, he⟩ := H.cluster_props hN hε hM le_rfl hc
  exact ⟨c, ha, hb, hc', hd, hc, he⟩

end IsSol

end AnisotropicLocalLaws
