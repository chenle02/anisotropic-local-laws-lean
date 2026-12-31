import Mathlib

/-! # Smooth cutoffs and bounded test functions

`exists_lss_cutoff` constructs C² cutoffs for arbitrary real sets with derivative
bounds controlled by the inverse square of their scale.
`LssClass` records C² regularity and three bounds on a neighborhood of a set.
`lss_mul_bounds` and `lss_mul_cutoff` control products with cutoffs.
-/

open MeasureTheory Set Metric Filter Topology
open scoped Convolution

namespace AnisotropicLocalLaws

/-! ### Cutoffs -/

theorem lss_conv_bound {f k : ℝ → ℝ} (hf : ∀ x, |f x| ≤ 1) (hk : Integrable k) (x : ℝ) :
    |(f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] k) x| ≤ ∫ s, |k s| := by
  rw [convolution_def, ← integral_sub_left_eq_self (fun s => |k s|) volume x]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
    (Eventually.of_forall fun s => abs_nonneg _) (hk.abs.comp_sub_left x)
    (Eventually.of_forall fun s => ?_))
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hf s)

/-- Cutoffs at scale `1`. -/
theorem exists_lss_cutoff_one : ∃ C : ℝ, 1 ≤ C ∧ ∀ E : Set ℝ, ∃ ψ : ℝ → ℝ, ContDiff ℝ 2 ψ ∧
    (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧ (∀ x ∈ E, ψ x = 1) ∧ (∀ x, ψ x ≠ 0 → x ∈ thickening (3 / 4) E) ∧
    (∀ x, |deriv ψ x| ≤ C) ∧ ∀ x, |deriv (deriv ψ) x| ≤ C := by
  let φ : ContDiffBump (0 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  set k : ℝ → ℝ := φ.normed volume with hk
  have k2 : ContDiff ℝ 2 k := φ.contDiff_normed (n := 2)
  have kc : HasCompactSupport k := φ.hasCompactSupport_normed
  have k1' : ContDiff ℝ 1 (deriv k) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp (by simpa using! k2)).2.2
  have kc' : HasCompactSupport (deriv k) := kc.deriv
  have i0 : Integrable k := φ.integrable_normed
  have i1 : Integrable (deriv k) := k1'.continuous.integrable_of_hasCompactSupport kc'
  have i2 : Integrable (deriv (deriv k)) :=
    (k1'.continuous_deriv le_rfl).integrable_of_hasCompactSupport kc'.deriv
  refine ⟨max 1 (max (∫ s, |deriv k s|) (∫ s, |deriv (deriv k) s|)), le_max_left _ _,
    fun E => ?_⟩
  set f : ℝ → ℝ := (thickening (1 / 2) E).indicator fun _ => 1 with hf
  have hU : MeasurableSet (thickening (1 / 2) E) := isOpen_thickening.measurableSet
  have f0 : ∀ x, 0 ≤ f x := fun x => indicator_nonneg (fun _ _ => zero_le_one) x
  have f1 : ∀ x, |f x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (f0 x)]
    exact indicator_le_self' (fun _ _ => zero_le_one) x |>.trans le_rfl
  have fl : LocallyIntegrable f := (locallyIntegrable_const (1 : ℝ)).indicator hU
  set L := ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ) with hL
  have d1 : deriv (f ⋆[L, volume] k) = f ⋆[L, volume] deriv k := funext fun x =>
    (kc.hasDerivAt_convolution_right L fl (k2.of_le (by norm_num)) x).deriv
  have d2 : deriv (f ⋆[L, volume] deriv k) = f ⋆[L, volume] deriv (deriv k) := funext fun x =>
    (kc'.hasDerivAt_convolution_right L fl k1' x).deriv
  have kpos : ∀ x, 0 ≤ k x := φ.nonneg_normed
  have ks : ∀ x, k x ≠ 0 → |x| < 1 / 4 := fun x hx => by
    have : x ∈ Function.support k := hx
    rw [hk, φ.support_normed_eq, mem_ball_zero_iff, Real.norm_eq_abs] at this
    exact this
  have val : ∀ x, (f ⋆[L, volume] k) x = ∫ s, f s * k (x - s) := fun x => by
    rw [convolution_def]; simp [hL]
  refine ⟨f ⋆[L, volume] k, kc.contDiff_convolution_right L fl (n := 2) k2, fun x => ⟨?_, ?_⟩,
    fun x hx => ?_, fun x hx => ?_, fun x => ?_, fun x => ?_⟩
  · rw [val]; exact integral_nonneg fun s => mul_nonneg (f0 s) (kpos _)
  · refine (le_abs_self _).trans ((lss_conv_bound f1 i0 x).trans (le_of_eq ?_))
    rw [← φ.integral_normed (μ := volume)]
    exact integral_congr_ae (Eventually.of_forall fun s => abs_of_nonneg (kpos s))
  · rw [val, ← φ.integral_normed (μ := volume),
      ← integral_sub_left_eq_self (φ.normed volume) volume x]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    change f s * k (x - s) = k (x - s)
    by_cases h : k (x - s) = 0
    · rw [h, mul_zero]
    · have : s ∈ thickening (1 / 2) E := mem_thickening_iff.mpr ⟨x, hx, by
        rw [dist_comm, Real.dist_eq]; linarith [ks _ h]⟩
      rw [hf, indicator_of_mem this, one_mul]
  · rw [val] at hx
    obtain ⟨s, hs⟩ : ∃ s, f s * k (x - s) ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hx (by simp [hc])
    have h1 : s ∈ thickening (1 / 2) E := by
      by_contra hc
      exact hs (by rw [hf, indicator_of_notMem hc, zero_mul])
    obtain ⟨e, he, h2⟩ := mem_thickening_iff.mp h1
    refine mem_thickening_iff.mpr ⟨e, he, ?_⟩
    have h3 := ks _ (right_ne_zero_of_mul hs)
    have := dist_triangle x s e
    rw [Real.dist_eq x s] at this
    linarith
  · rw [d1]; exact (lss_conv_bound f1 i1 x).trans ((le_max_left _ _).trans (le_max_right _ _))
  · rw [d1, d2]
    exact (lss_conv_bound f1 i2 x).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- One constant gives C² cutoffs for every real set and every scale `0 < t ≤ 1`,
equal to one on the set, between zero and one, supported in its closed t-neighborhood,
and with first and second derivatives bounded by `C/t²`. -/
theorem exists_lss_cutoff : ∃ C : ℝ, 1 ≤ C ∧ ∀ (E : Set ℝ) (t : ℝ), 0 < t → t ≤ 1 →
    ∃ ψ : ℝ → ℝ, ContDiff ℝ 2 ψ ∧ (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧ (∀ x ∈ E, ψ x = 1) ∧
      tsupport ψ ⊆ cthickening t E ∧ (∀ x, |deriv ψ x| ≤ C / t ^ 2) ∧
        ∀ x, |deriv (deriv ψ) x| ≤ C / t ^ 2 := by
  obtain ⟨C, hC, H⟩ := exists_lss_cutoff_one
  refine ⟨C, hC, fun E t ht ht1 => ?_⟩
  obtain ⟨ψ, h1, h2, h3, h4, h5, h6⟩ := H {s | t * s ∈ E}
  have e1 : deriv (fun x => ψ (t⁻¹ * x)) = fun x => t⁻¹ * deriv ψ (t⁻¹ * x) := by
    funext x; simpa using deriv_comp_mul_left t⁻¹ ψ x
  have e2 : deriv (fun x => t⁻¹ * deriv ψ (t⁻¹ * x)) =
      fun x => t⁻¹ * (t⁻¹ * deriv (deriv ψ) (t⁻¹ * x)) := by
    funext x
    rw [deriv_const_mul_field]
    congr 1
    simpa using deriv_comp_mul_left t⁻¹ (deriv ψ) x
  have hti : 1 ≤ t⁻¹ := (one_le_inv₀ ht).mpr ht1
  refine ⟨fun x => ψ (t⁻¹ * x), h1.comp (contDiff_const.mul contDiff_id), fun x => h2 _,
    fun x hx => h3 _ (by simpa [mul_inv_cancel_left₀ ht.ne'] using hx), ?_, fun x => ?_,
    fun x => ?_⟩
  · refine closure_minimal (fun x hx => ?_) isClosed_cthickening
    obtain ⟨e, he, hd⟩ := mem_thickening_iff.mp (h4 _ hx)
    refine thickening_subset_cthickening _ _ (mem_thickening_iff.mpr ⟨t * e, he, ?_⟩)
    rw [Real.dist_eq] at hd ⊢
    have : x - t * e = t * (t⁻¹ * x - e) := by field_simp
    rw [this, abs_mul, abs_of_pos ht]
    nlinarith
  · rw [e1, abs_mul, abs_of_pos (by positivity)]
    calc t⁻¹ * |deriv ψ (t⁻¹ * x)| ≤ t⁻¹ * (t⁻¹ * C) := by
          gcongr
          exact (h5 _).trans (le_mul_of_one_le_left (by linarith) hti)
      _ = C / t ^ 2 := by field_simp
  · rw [e1, e2, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < t⁻¹)]
    calc t⁻¹ * (t⁻¹ * |deriv (deriv ψ) (t⁻¹ * x)|) ≤ t⁻¹ * (t⁻¹ * C) := by gcongr; exact h6 _
      _ = C / t ^ 2 := by field_simp

/-! ### The class of test functions -/

/-- A function is C² on the open δ-neighborhood of S, with its value and first two
derivatives bounded there by K. Its values outside the neighborhood are unrestricted. -/
structure LssClass (S : Set ℝ) (δ K : ℝ) (f : ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ 2 f (thickening δ S)
  bound0 : ∀ x ∈ thickening δ S, |f x| ≤ K
  bound1 : ∀ x ∈ thickening δ S, |deriv f x| ≤ K
  bound2 : ∀ x ∈ thickening δ S, |deriv (deriv f) x| ≤ K

theorem lss_deriv_facts {N : Set ℝ} (hN : IsOpen N) {u : ℝ → ℝ} (hu : ContDiffOn ℝ 2 u N) {x : ℝ}
    (hx : x ∈ N) : DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ (deriv u) x := by
  have h1 := hu.contDiffAt (hN.mem_nhds hx)
  refine ⟨h1.differentiableAt (by norm_num), ?_⟩
  have h2 : ContDiffOn ℝ 1 (deriv u) N :=
    ((contDiffOn_succ_iff_deriv_of_isOpen (n := 1) hN).mp (by simpa using! hu)).2.2
  exact (h2.contDiffAt (hN.mem_nhds hx)).differentiableAt (by norm_num)

/-- Derivatives of a product `u v` on an open set. -/
theorem lss_mul_bounds {N : Set ℝ} (hN : IsOpen N) {u v : ℝ → ℝ} {a0 a1 a2 D : ℝ}
    (hu : ContDiffOn ℝ 2 u N) (hv : ContDiffOn ℝ 2 v N)
    (u0 : ∀ x ∈ N, |u x| ≤ a0) (u1 : ∀ x ∈ N, |deriv u x| ≤ a1)
    (u2 : ∀ x ∈ N, |deriv (deriv u) x| ≤ a2) (v0 : ∀ x ∈ N, |v x| ≤ 1)
    (v1 : ∀ x ∈ N, |deriv v x| ≤ D) (v2 : ∀ x ∈ N, |deriv (deriv v) x| ≤ D) {x : ℝ} (hx : x ∈ N) :
    |u x * v x| ≤ a0 ∧ |deriv (fun y => u y * v y) x| ≤ a1 + a0 * D ∧
      |deriv (deriv fun y => u y * v y) x| ≤ a2 + 2 * (a1 * D) + a0 * D := by
  have b0 := u0 x hx
  have b1 := u1 x hx
  have b2 := u2 x hx
  have c0 := v0 x hx
  have c1 := v1 x hx
  have c2 := v2 x hx
  have n0 : 0 ≤ a0 := (abs_nonneg _).trans b0
  have n1 : 0 ≤ a1 := (abs_nonneg _).trans b1
  have n2 : 0 ≤ a2 := (abs_nonneg _).trans b2
  have e1 : ∀ y ∈ N, deriv (fun y => u y * v y) y = deriv u y * v y + u y * deriv v y :=
    fun y hy => deriv_fun_mul (lss_deriv_facts hN hu hy).1 (lss_deriv_facts hN hv hy).1
  have e2 : deriv (deriv fun y => u y * v y) x = deriv (deriv u) x * v x +
      deriv u x * deriv v x + (deriv u x * deriv v x + u x * deriv (deriv v) x) := by
    have h : deriv (fun y => u y * v y) =ᶠ[𝓝 x] fun y => deriv u y * v y + u y * deriv v y :=
      (hN.mem_nhds hx |> fun h => Filter.mem_of_superset h fun y hy => e1 y hy)
    obtain ⟨p1, p2⟩ := lss_deriv_facts hN hu hx
    obtain ⟨q1, q2⟩ := lss_deriv_facts hN hv hx
    rw [h.deriv_eq, deriv_fun_add (p2.fun_mul q1) (p1.fun_mul q2), deriv_fun_mul p2 q1,
      deriv_fun_mul p1 q2]
  have m : ∀ {s t S T : ℝ}, |s| ≤ S → |t| ≤ T → 0 ≤ S → |s * t| ≤ S * T := fun h h' h0 => by
    rw [abs_mul]; exact mul_le_mul h h' (abs_nonneg _) h0
  refine ⟨by simpa using m b0 c0 n0, ?_, ?_⟩
  · rw [e1 x hx]
    exact (abs_add_le _ _).trans (add_le_add (by simpa using m b1 c0 n1) (m b0 c1 n0))
  · rw [e2]
    have := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (m b2 c0 n2) (m b1 c1 n1))) ((abs_add_le _ _).trans
      (add_le_add (m b1 c1 n1) (m b0 c2 n0))))
    linarith

/-- The product with a cutoff supported in the open set `N` is `C²` on `ℝ`, with the bounds of
`lss_mul_bounds` everywhere. -/
theorem lss_mul_cutoff {N : Set ℝ} (hN : IsOpen N) {u v : ℝ → ℝ} {a0 a1 a2 D : ℝ}
    (n0 : 0 ≤ a0) (n1 : 0 ≤ a1) (n2 : 0 ≤ a2) (nD : 0 ≤ D)
    (hu : ContDiffOn ℝ 2 u N) (hv : ContDiff ℝ 2 v) (hs : tsupport v ⊆ N)
    (u0 : ∀ x ∈ N, |u x| ≤ a0) (u1 : ∀ x ∈ N, |deriv u x| ≤ a1)
    (u2 : ∀ x ∈ N, |deriv (deriv u) x| ≤ a2) (v0 : ∀ x, |v x| ≤ 1)
    (v1 : ∀ x, |deriv v x| ≤ D) (v2 : ∀ x, |deriv (deriv v) x| ≤ D) :
    ContDiff ℝ 2 (fun y => u y * v y) ∧ ∀ x, |u x * v x| ≤ a0 ∧
      |deriv (fun y => u y * v y) x| ≤ a1 + a0 * D ∧
      |deriv (deriv fun y => u y * v y) x| ≤ a2 + 2 * (a1 * D) + a0 * D := by
  have off : ∀ x, x ∉ N → (fun y => u y * v y) =ᶠ[𝓝 x] fun _ => 0 := fun x hx => by
    have h : v =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h => hx (hs h)
    filter_upwards [h] with y hy
    rw [hy, Pi.zero_apply, mul_zero]
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_, fun x => ?_⟩
  · by_cases hx : x ∈ N
    · exact (hu.contDiffAt (hN.mem_nhds hx)).mul hv.contDiffAt
    · exact contDiffAt_const.congr_of_eventuallyEq (off x hx)
  · by_cases hx : x ∈ N
    · exact lss_mul_bounds hN hu hv.contDiffOn u0 u1 u2 (fun x _ => v0 x) (fun x _ => v1 x)
        (fun x _ => v2 x) hx
    · have h := off x hx
      have h' : deriv (fun y => u y * v y) =ᶠ[𝓝 x] fun _ => 0 := by simpa using h.deriv
      have h0 : u x * v x = 0 := h.eq_of_nhds
      have h1 : deriv (fun y => u y * v y) x = 0 := h'.eq_of_nhds
      have h2 : deriv (deriv fun y => u y * v y) x = 0 := by rw [h'.deriv_eq, deriv_const]
      rw [h0, h1, h2, abs_zero]
      exact ⟨n0, by positivity, by positivity⟩

end AnisotropicLocalLaws
