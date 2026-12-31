import AnisotropicLocalLaws.Dyson.RealBranch
import AnisotropicLocalLaws.Edge.EdgeBounds

/-! # Lower bounds on the scalar stability factor

`edge_deriv_taylor` bounds the error in linearizing a derivative at a critical point.
`EdgeData.D_eq_deriv` identifies the stability factor with the derivative of the edge map.
`EdgeData.D_near` and `EdgeData.D_far` bound that factor below near and away from the edge.
-/


open Metric Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators Topology

namespace AnisotropicLocalLaws

/-- **Taylor's formula for `f'` at a critical point `c`**: if `|f| ≤ K₀` on `{|h - c| < r₁}` and
`f'(c) = 0`, then `|f'(h) - f''(c)(h - c)| ≤ (K/2)|h - c|²` for `|h - c| < r₁/2`, with
`K = 6K₀(2/r₁)³`. -/
theorem edge_deriv_taylor {f : ℂ → ℂ} {c a : ℂ} {r1 K0 : ℝ} (hr : 0 < r1)
    (hf : DifferentiableOn ℂ f (ball c r1)) (hK : ∀ h ∈ ball c r1, ‖f h‖ ≤ K0)
    (hd : deriv f c = 0) (ha : deriv (deriv f) c = a) {h : ℂ} (hh : h ∈ ball c (r1 / 2)) :
    ‖deriv f h - a * (h - c)‖ ≤ edgeKgen K0 r1 / 2 * ‖h - c‖ ^ 2 := by
  have hr2 : 0 < r1 / 2 := by positivity
  have hsub : ball c (r1 / 2) ⊆ ball c r1 := ball_subset_ball (by linarith)
  have hf1 : DifferentiableOn ℂ (deriv f) (ball c r1) := hf.deriv isOpen_ball
  have hf2 : DifferentiableOn ℂ (deriv (deriv f)) (ball c r1) := hf1.deriv isOpen_ball
  have at1 : ∀ x ∈ ball c (r1 / 2), DifferentiableAt ℂ (deriv f) x := fun x hx =>
    hf1.differentiableAt (isOpen_ball.mem_nhds (hsub hx))
  have at2 : ∀ x ∈ ball c (r1 / 2), DifferentiableAt ℂ (deriv (deriv f)) x := fun x hx =>
    hf2.differentiableAt (isOpen_ball.mem_nhds (hsub hx))
  have h3 : ∀ x ∈ ball c (r1 / 2), ‖deriv (deriv (deriv f)) x‖ ≤ edgeKgen K0 r1 := by
    intro x hx
    have hs : closedBall x (r1 / 2) ⊆ ball c r1 := by
      intro y hy
      rw [mem_ball] at hx ⊢
      rw [mem_closedBall] at hy
      linarith [dist_triangle y x c]
    have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 3 hr2
      ((hf.mono hs).diffContOnCl_ball Subset.rfl)
      (fun z hz => hK z (hs (sphere_subset_closedBall hz)))
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one] at h
    refine h.trans (le_of_eq ?_)
    rw [edgeKgen]
    simp only [Nat.factorial]
    push_cast
    field_simp
  have hc : c ∈ ball c (r1 / 2) := mem_ball_self hr2
  have h2 : ∀ x ∈ ball c (r1 / 2), ‖deriv (deriv f) x - a‖ ≤ edgeKgen K0 r1 * ‖x - c‖ := by
    intro x hx
    rw [← ha]
    exact (convex_ball c (r1 / 2)).norm_image_sub_le_of_norm_deriv_le at2 h3 hc hx
  set K := edgeKgen K0 r1
  -- the segment from `c` to `h`
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, c + (t : ℂ) * (h - c) ∈ ball c (r1 / 2) := by
    intro t ht
    rw [mem_ball_iff_norm] at hh ⊢
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hh
  have hder : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => deriv f (c + (t : ℂ) * (h - c)) - a * ((t : ℂ) * (h - c)))
        ((deriv (deriv f) (c + (t : ℂ) * (h - c)) - a) * (h - c)) t := by
    intro t ht
    have e1 : HasDerivAt (fun t : ℝ => (t : ℂ) * (h - c)) (h - c) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (h - c)
    have e2 := (at1 _ (hseg t ht)).hasDerivAt.comp t (e1.const_add c)
    refine (e2.sub (e1.const_mul a)).congr_deriv ?_
    ring
  have hB : ∀ t : ℝ, HasDerivAt (fun t : ℝ => K / 2 * ‖h - c‖ ^ 2 * t ^ 2)
      (K * ‖h - c‖ ^ 2 * t) t := by
    intro t
    refine ((hasDerivAt_pow 2 t).const_mul (K / 2 * ‖h - c‖ ^ 2)).congr_deriv ?_
    norm_num
    ring
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := fun t : ℝ => deriv f (c + (t : ℂ) * (h - c)) - a * ((t : ℂ) * (h - c)))
    (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hder t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (by simp [hd]) hB
    (fun t ht => by
      have h4 := h2 _ (hseg t (Ico_subset_Icc_self ht))
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1] at h4
      rw [norm_mul]
      calc _ ≤ K * (t * ‖h - c‖) * ‖h - c‖ := mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
        _ = _ := by ring) (right_mem_Icc.mpr zero_le_one)
  simpa using key

section Matrix
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ} {τ₀ τ e he : ℝ}

/-- A quadratic error bound for linearizing the complex edge-map derivative at the edge. -/
theorem EdgeData.zt_taylor (H : EdgeData B A τ₀ τ e he) {h : ℂ}
    (hh : h ∈ ball (he : ℂ) (edgeRc τ₀ τ)) :
    ‖deriv (zt B A) h - ((deriv (deriv (xtilde B A)) he : ℝ) : ℂ) * (h - he)‖ ≤
      edgeKc τ₀ τ / 2 * ‖h - he‖ ^ 2 := by
  have hr := edgeR1_pos H.tau0_pos H.tau_pos
  have hd : DifferentiableOn ℂ (zt B A) (ball (he : ℂ) (edgeR1 τ₀ τ)) := fun h hh =>
    (H.step2 hh).2.2.2.1.differentiableWithinAt
  obtain ⟨-, d1, d2⟩ := edge_derivs H.symm_B H.symm_A H.tau_pos H.regular hr hd
  have h1 : edgeRc τ₀ τ ≤ edgeR1 τ₀ τ / 4 := min_le_left _ _
  exact edge_deriv_taylor hr hd (fun h hh => (H.step2 hh).2.2.2.2) d1 d2
    (ball_subset_ball (by linarith) hh)

/-- A quadratic error bound for linearizing the real edge-map derivative at the edge. -/
theorem EdgeData.xtilde_taylor (H : EdgeData B A τ₀ τ e he) {h : ℝ}
    (hh : |h - he| < edgeRc τ₀ τ) :
    |deriv (xtilde B A) h - deriv (deriv (xtilde B A)) he * (h - he)| ≤
      edgeKc τ₀ τ / 2 * |h - he| ^ 2 := by
  have hb : (h : ℂ) ∈ ball (he : ℂ) (edgeRc τ₀ τ) := by
    rw [mem_ball_iff_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hh
  have hlt := edgeRc_lt H.tau0_pos H.tau_pos
  have hr2 : edgeR1 τ₀ τ ≤ τ / 2 := min_le_left _ _
  have hI : h ∈ Ioo (he - τ) (he + τ) := by
    have := abs_lt.mp hh
    have := H.tau_pos
    constructor <;> linarith
  have h1 := H.zt_taylor hb
  have h2 := (deriv_ofReal_of_real (H.step2 (ball_subset_ball hlt.le hb)).2.2.2.1
    (by filter_upwards [isOpen_Ioo.mem_nhds hI] with s hs
        using (zt_ofReal (H.regular.nhd hs)).2)).2
  rw [h2, ← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at h1
  exact h1

/-- The complex edge-map derivative is at least `3*τ/4` times the distance to its critical point. -/
theorem EdgeData.zt_deriv_ge (H : EdgeData B A τ₀ τ e he) {h : ℂ}
    (hh : h ∈ ball (he : ℂ) (edgeRc τ₀ τ)) :
    3 / 4 * τ * ‖h - he‖ ≤ ‖deriv (zt B A) h‖ := by
  have hK := edgeKc_pos H.tau0_pos H.tau_pos
  have h1 := H.zt_taylor hh
  set a := deriv (deriv (xtilde B A)) he
  have h2 : τ * ‖h - he‖ ≤ ‖((a : ℝ) : ℂ) * (h - he)‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right H.regular.curv (norm_nonneg _)
  have h3 : edgeKc τ₀ τ * ‖h - he‖ ≤ τ / 2 := by
    have h4 : ‖h - he‖ ≤ τ / (2 * edgeKc τ₀ τ) :=
      (mem_ball_iff_norm.mp hh).le.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h4
    linarith
  have h5 := norm_sub_norm_le (((a : ℝ) : ℂ) * (h - he)) (deriv (zt B A) h)
  rw [norm_sub_rev] at h5
  have h6 : edgeKc τ₀ τ / 2 * ‖h - he‖ ^ 2 ≤ τ / 4 * ‖h - he‖ := by
    calc _ = edgeKc τ₀ τ * ‖h - he‖ * (‖h - he‖ / 2) := by ring
      _ ≤ τ / 2 * (‖h - he‖ / 2) := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = _ := by ring
  linarith

/-- The scalar stability factor equals the edge-map derivative at the deterministic parameter. -/
theorem EdgeData.D_eq_deriv (H : EdgeData B A τ₀ τ e he) {w : ℂ} (hw : 0 < w.im)
    (hb : w - phi A (mdet B A w) ∈ ball (he : ℂ) (edgeRc τ₀ τ))
    (hm : mdet B A w = mtC n B (w - phi A (mdet B A w))) :
    1 - Sfac1 B A w (mdet B A w) (mdet B A w) * Sfac2 A (mdet B A w) (mdet B A w) =
      deriv (zt B A) (w - phi A (mdet B A w)) := by
  obtain ⟨hp, hn⟩ := H.nonempty
  have hlt := edgeRc_lt H.tau0_pos H.tau_pos
  have hmi := (mdet_spec H.symm_B H.symm_A hw).1
  have hS1 : Sfac1 B A w (mdet B A w) (mdet B A w) =
      ninv n * Matrix.trace (Mof B (w - phi A (mdet B A w)) 0 *
        Mof B (w - phi A (mdet B A w)) 0) := by rw [Sfac1, Mof_eq_sub]
  have hU2 : IsUnit (1 + mdet B A w • cx A) := isUnit_one_add_smul H.symm_A hmi
  rw [hS1]
  set h := w - phi A (mdet B A w)
  have hU1 : IsUnit (cx B + (0 - h) • (1 : Matrix p p ℂ)) := by
    have := (H.step2 (ball_subset_ball hlt.le hb)).1
    rwa [zero_sub, neg_smul, ← sub_eq_add_neg]
  rw [hm] at hU2 ⊢
  have h1 : HasDerivAt (zt B A) (1 + -(ninv n * Matrix.trace (cx A * Rof A (mtC n B h) *
      (cx A * Rof A (mtC n B h)))) * (ninv n * Matrix.trace (Mof B h 0 * Mof B h 0))) h :=
    (hasDerivAt_id h).add ((phi_hasDerivAt A hU2).comp h (extMtC_hasDerivAt B hU1))
  rw [h1.deriv, Sfac2]
  simp only [mul_assoc]
  ring

/-- `|w - e| < 2τ_*` when `|E - e| ≤ τ_*`, `0 < η ≤ τ_*`. -/
theorem norm_sub_lt_two {w : ℂ} {T : ℝ} (hT : 0 < T) (h1 : |w.re - e| ≤ T) (h0 : 0 < w.im)
    (h2 : w.im ≤ T) : ‖w - e‖ < 2 * T := by
  have e1 : ‖w - e‖ ^ 2 = (w.re - e) ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
    ring
  have e2 : (w.re - e) ^ 2 ≤ T ^ 2 := by
    rw [← sq_abs (w.re - e)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rw [e1]; nlinarith

/-- The stability factor is bounded below by a constant times the square root of
`|Re w - e| + Im w` near the edge. -/
theorem EdgeData.D_near (H : EdgeData B A τ₀ τ e he) {w : ℂ} (hw : 0 < w.im)
    (hwe : ‖w - e‖ < 2 * edgeTau τ₀ τ) :
    3 / 4 * τ * (edgeLow τ₀ τ * √(|w.re - e| + w.im)) ≤
      ‖1 - Sfac1 B A w (mdet B A w) (mdet B A w) * Sfac2 A (mdet B A w) (mdet B A w)‖ := by
  obtain ⟨ψ, hψ⟩ := H.chart
  have hane : deriv (deriv (xtilde B A)) he ≠ 0 := by
    intro h; have := H.regular.curv; rw [h, abs_zero] at this; linarith [H.tau_pos]
  obtain ⟨s, hs, hsi⟩ := exists_sqrt_im_pos
    (ζ := 2 * (w - e) / (deriv (deriv (xtilde B A)) he : ℝ)) (by
      rw [Complex.div_ofReal_im]
      have : (2 * (w - (e : ℂ))).im = 2 * w.im := by simp
      rw [this]
      exact div_ne_zero (by positivity) hane)
  obtain ⟨hb, hm, -⟩ := H.step3 hψ.1 hψ.2.1 hψ.2.2.1 hψ.2.2.2 hw hwe hs hsi
  rw [H.D_eq_deriv hw hb hm]
  refine le_trans ?_ (H.zt_deriv_ge hb)
  have := H.tau_pos
  exact mul_le_mul_of_nonneg_left (H.step4 hw hwe).2.2.1.1 (by positivity)

/-- Above the edge height cutoff, the stability factor is at least `edgeTau/imhH`. -/
theorem EdgeData.D_high (H : EdgeData B A τ₀ τ e he) {τ' : ℝ} (hτ' : τ' ≤ edgeTau τ₀ τ) {w : ℂ}
    (hw : w ∈ ThetaEdge τ τ' e) (hη : edgeTau τ₀ τ < w.im) :
    edgeTau τ₀ τ / imhH τ τ₀ ≤
      ‖1 - Sfac1 B A w (mdet B A w) (mdet B A w) * Sfac2 A (mdet B A w) (mdet B A w)‖ := by
  obtain ⟨hp, hn⟩ := H.nonempty
  have hT := edgeTau_pos H.tau0_pos H.tau_pos
  have hw0 := hw.2.2.1
  have hs := mdet_spec H.symm_B H.symm_A hw0
  obtain ⟨-, ⟨h1, -⟩, h2, -⟩ := H.step6 hτ' hw hη
  refine le_trans ?_ (D_lower H.symm_B H.symm_A hw0 hs.1 hs.2 (isUnit_one_add_smul H.symm_A hs.1)
    (isUnit_Mof_of_im H.symm_B H.symm_A hw0 hs.1))
  exact div_le_div₀ hw0.le hη.le (hT.trans_le h1) h2

/-- The lower bound of `|D|` away from the edge point:
`c_D = min{(3/4)τ c₁ √(τ_*/32), τ_*/H}`. -/
noncomputable def edgeCD (τ₀ τ : ℝ) : ℝ :=
  min (3 / 4 * τ * (edgeLow τ₀ τ * √(edgeTau τ₀ τ / 32))) (edgeTau τ₀ τ / imhH τ τ₀)

theorem edgeCD_pos {τ₀ τ : ℝ} (h0 : 0 < τ₀) (h : 0 < τ) : 0 < edgeCD τ₀ τ := by
  have h1 := edgeLow_pos h0 h
  have h2 := edgeTau_pos h0 h
  have h3 := imhH_pos h h0
  unfold edgeCD
  exact lt_min (by positivity) (by positivity)

/-- The stability factor is at least `edgeCD` when energy distance or height is at least
`edgeTau/32` within the edge domain. -/
theorem EdgeData.D_far (H : EdgeData B A τ₀ τ e he) {τ' : ℝ} (hτ' : τ' ≤ edgeTau τ₀ τ) {w : ℂ}
    (hw : w ∈ ThetaEdge τ τ' e)
    (h : edgeTau τ₀ τ / 32 ≤ |w.re - e| ∨ edgeTau τ₀ τ / 32 ≤ w.im) :
    edgeCD τ₀ τ ≤
      ‖1 - Sfac1 B A w (mdet B A w) (mdet B A w) * Sfac2 A (mdet B A w) (mdet B A w)‖ := by
  have hT := edgeTau_pos H.tau0_pos H.tau_pos
  have hτ := H.tau_pos
  have hl := edgeLow_pos H.tau0_pos H.tau_pos
  have hw0 := hw.2.2.1
  rcases le_or_gt w.im (edgeTau τ₀ τ) with hη | hη
  · refine (min_le_left _ _).trans (le_trans ?_
      (H.D_near hw0 (norm_sub_lt_two hT (hw.2.1.trans hτ') hw0 hη)))
    have h1 : edgeTau τ₀ τ / 32 ≤ |w.re - e| + w.im := by
      rcases h with h | h
      · linarith
      · linarith [abs_nonneg (w.re - e)]
    have h2 := Real.sqrt_le_sqrt h1
    gcongr
  · exact (min_le_right _ _).trans (H.D_high hτ' hw hη)

end Matrix

end AnisotropicLocalLaws
