import AnisotropicLocalLaws.Edge.SupportNearEdge

/-! # Uniform bounds near a regular edge

`ThetaEdge` defines the upper half-plane domain around a real edge.
`regular_edge_bounds` controls the deterministic inverses and scalar imaginary parts there.
`regular_edge_side` identifies the local support side from an adjacent gap.
-/


open Metric Set MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator BigOperators Topology ComplexConjugate

namespace AnisotropicLocalLaws

/-- The bound of `‖M‖ + ‖R‖`. -/
noncomputable def edgeCM (τ₀ τ : ℝ) : ℝ :=
  max (2 / τ + 2 * edgeL τ₀ τ) (imhUp (edgeTau τ₀ τ) τ τ₀)

/-- The lower comparison constant for the scalar edge bounds. -/
noncomputable def edgeClo (τ₀ τ : ℝ) : ℝ :=
  min (edgeLow τ₀ τ * min 1 (edgeAlo τ₀))
    (min (edgeTau τ₀ τ) (imhLow (edgeTau τ₀ τ) τ τ₀) / √(2 / τ))

/-- The upper comparison constant for the scalar edge bounds. -/
noncomputable def edgeCup (τ₀ τ : ℝ) : ℝ :=
  max (edgeUp τ * max 1 (edgeAup τ₀ τ))
    (max (imhH τ τ₀ + 4 * τ₀⁻¹ ^ 2) (τ₀⁻¹ / edgeTau τ₀ τ) * (√(2 / τ) / edgeTau τ₀ τ))

theorem edgeClo_pos {τ₀ τ : ℝ} (h0 : 0 < τ₀) (h : 0 < τ) : 0 < edgeClo τ₀ τ := by
  have h1 := edgeLow_pos h0 h
  have h2 := edgeAlo_pos h0
  have h3 := edgeTau_pos h0 h
  have h4 := imhLow_pos (ω := edgeTau τ₀ τ) h3 h h0
  unfold edgeClo
  exact lt_min (mul_pos h1 (lt_min one_pos h2)) (div_pos (lt_min h3 h4) (by positivity))

/-- The domain with bounded energy and height and real part close to the edge. -/
def ThetaEdge (τ τ' e : ℝ) : Set ℂ :=
  {z | |z.re| ≤ τ⁻¹ ∧ |z.re - e| ≤ τ' ∧ 0 < z.im ∧ z.im ≤ τ⁻¹}

section Matrix
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ} {τ₀ τ e he : ℝ} {F : Measure ℝ}

/-- Away from zero height, the deterministic inverse norms and scalar parameters have
uniform upper and lower bounds on the edge domain. -/
theorem EdgeData.step6 (H : EdgeData B A τ₀ τ e he) {τ' : ℝ} (hτ' : τ' ≤ edgeTau τ₀ τ) {z : ℂ}
    (hz : z ∈ ThetaEdge τ τ' e) (hη : edgeTau τ₀ τ < z.im) :
    ‖Mof B z (phi A (mdet B A z))‖ + ‖Rof A (mdet B A z)‖ ≤ imhUp (edgeTau τ₀ τ) τ τ₀ ∧
      (edgeTau τ₀ τ ≤ (z - phi A (mdet B A z)).im ∧
        ‖z - phi A (mdet B A z) - he‖ ≤ imhH τ τ₀ + 4 * τ₀⁻¹ ^ 2) ∧
      (z - phi A (mdet B A z)).im ≤ imhH τ τ₀ ∧
      (imhLow (edgeTau τ₀ τ) τ τ₀ ≤ (mdet B A z).im ∧
        (mdet B A z).im ≤ τ₀⁻¹ / edgeTau τ₀ τ) ∧
      (edgeTau τ₀ τ / √(2 / τ) * √(2 / τ) ≤ √(|z.re - e| + z.im) * √(2 / τ) ∧
        √(|z.re - e| + z.im) ≤ √(2 / τ)) ∧
      edgeTau τ₀ τ / √(2 / τ) ≤ z.im / √(|z.re - e| + z.im) ∧
      z.im / √(|z.re - e| + z.im) ≤ √(2 / τ) := by
  obtain ⟨hp, hn⟩ := H.nonempty
  obtain ⟨z1, z2, z3, z4⟩ := hz
  have hτ := H.tau_pos
  have hτ0 := H.tau0_pos
  have hT := edgeTau_pos hτ0 hτ
  have hT1 : edgeTau τ₀ τ ≤ 1 := (edgeTau_le hτ0 hτ H.tau_le).trans H.tau_le
  have hτi : 1 ≤ τ⁻¹ := (one_le_inv₀ hτ).mpr H.tau_le
  have hnA : ‖cx A‖ ≤ τ₀⁻¹ := by rw [norm_cx]; exact H.norm_A
  have hnB : ‖cx B‖ ≤ τ₀⁻¹ := by rw [norm_cx]; exact H.norm_B
  have hzn : ‖z‖ ≤ 2 * τ⁻¹ := by
    refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
    rw [abs_of_pos z3]; linarith
  have hq : z.im ≤ (z - phi A (mdet B A z)).im := by
    rw [Complex.sub_im]
    linarith [phi_im_nonpos H.symm_A (mdet_spec H.symm_B H.symm_A z3).1]
  have hqT : edgeTau τ₀ τ ≤ (z - phi A (mdet B A z)).im := hη.le.trans hq
  obtain ⟨i1, i2⟩ := Imh_criterion H.symm_B H.symm_A hτ0 H.tau0_le hnA hnB H.aspect_low
    H.aspect_up hT hT1 hτ z3 hzn hqT
  have hh : ‖z - phi A (mdet B A z)‖ ≤ imhH τ τ₀ := by
    refine (norm_h_le H.symm_B H.symm_A z3 hτ0 H.tau0_le hnA hnB H.aspect_up).trans ?_
    unfold imhH
    gcongr
  have hm : (mdet B A z).im ≤ τ₀⁻¹ / edgeTau τ₀ τ := by
    refine ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans
      ((norm_mdet_le H.symm_B H.symm_A z3).trans ?_)
    exact div_le_div₀ (by positivity) H.aspect_up hT hqT
  set q := √(|z.re - e| + z.im) with hqd
  set S := √(2 / τ) with hS
  have hκ0 := abs_nonneg (z.re - e)
  have h2τ : 2 / τ = 2 * τ⁻¹ := div_eq_mul_inv _ _
  have hqS : q ≤ S := Real.sqrt_le_sqrt (by rw [h2τ]; linarith)
  have hS0 : 0 < S := by positivity
  have hq0 : 0 < q := Real.sqrt_pos.mpr (by linarith)
  have hηq : √z.im ≤ q := Real.sqrt_le_sqrt (by linarith)
  have hS1 : 1 ≤ S := by
    rw [hS, Real.one_le_sqrt, h2τ]; linarith
  have hTq : edgeTau τ₀ τ ≤ q := by
    refine le_trans ?_ hηq
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith
  refine ⟨i1, ⟨hqT, ?_⟩, ?_, ⟨i2, hm⟩, ⟨?_, hqS⟩, ?_, ?_⟩
  · refine (norm_sub_le _ _).trans (add_le_add hh ?_)
    rw [Complex.norm_real, Real.norm_eq_abs]; exact H.step1.1
  · exact ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans hh
  · rw [div_mul_cancel₀ _ hS0.ne']
    calc edgeTau τ₀ τ ≤ q := hTq
      _ = q * 1 := (mul_one q).symm
      _ ≤ q * S := mul_le_mul_of_nonneg_left hS1 hq0.le
  · exact div_le_div₀ z3.le hη.le hq0 hqS
  · rw [div_le_iff₀ hq0]
    calc z.im = √z.im * √z.im := (Real.mul_self_sqrt z3.le).symm
      _ ≤ S * q := mul_le_mul (hηq.trans hqS) hηq (Real.sqrt_nonneg _) hS0.le

/-- `v₀ ≤ V ≤ V₁` and `T/S ≤ X ≤ S` give `(v₀/S) X ≤ V ≤ (V₁ S/T) X`. -/
theorem order_one_compare {v0 V V1 T S X : ℝ} (hv0 : 0 ≤ v0) (hV1 : 0 ≤ V1) (hT : 0 < T)
    (hS : 0 < S) (h0 : v0 ≤ V) (h1 : V ≤ V1) (hX0 : T / S ≤ X) (hX1 : X ≤ S) :
    v0 / S * X ≤ V ∧ V ≤ V1 * (S / T) * X := by
  constructor
  · calc v0 / S * X ≤ v0 / S * S := mul_le_mul_of_nonneg_left hX1 (by positivity)
      _ = v0 := div_mul_cancel₀ _ hS.ne'
      _ ≤ V := h0
  · calc V ≤ V1 := h1
      _ = V1 * (S / T) * (T / S) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hX0 (by positivity)

/-- Near a regular edge, the inverse norms stay bounded and the parameter displacement
has square-root size. The imaginary parts have square-root size inside the support
and height divided by square-root size outside it. Curvature determines the support side. -/
theorem regular_edge_bounds (H : EdgeData B A τ₀ τ e he) (hF : IsSpecMeasure B A F) :
    (0 < edgeTau τ₀ τ ∧ edgeTau τ₀ τ ≤ τ) ∧
    (∀ τ' : ℝ, 0 < τ' → τ' ≤ edgeTau τ₀ τ → ∀ z ∈ ThetaEdge τ τ' e,
      ‖Mof B z (phi A (mdet B A z))‖ + ‖Rof A (mdet B A z)‖ ≤ edgeCM τ₀ τ ∧
      (edgeClo τ₀ τ * √(|z.re - e| + z.im) ≤ ‖z - phi A (mdet B A z) - he‖ ∧
        ‖z - phi A (mdet B A z) - he‖ ≤ edgeCup τ₀ τ * √(|z.re - e| + z.im)) ∧
      (z.re ∈ F.support →
        (edgeClo τ₀ τ * √(|z.re - e| + z.im) ≤ (mdet B A z).im ∧
          (mdet B A z).im ≤ edgeCup τ₀ τ * √(|z.re - e| + z.im)) ∧
        edgeClo τ₀ τ * √(|z.re - e| + z.im) ≤ (z - phi A (mdet B A z)).im ∧
          (z - phi A (mdet B A z)).im ≤ edgeCup τ₀ τ * √(|z.re - e| + z.im)) ∧
      (z.re ∉ F.support →
        (edgeClo τ₀ τ * (z.im / √(|z.re - e| + z.im)) ≤ (mdet B A z).im ∧
          (mdet B A z).im ≤ edgeCup τ₀ τ * (z.im / √(|z.re - e| + z.im))) ∧
        edgeClo τ₀ τ * (z.im / √(|z.re - e| + z.im)) ≤ (z - phi A (mdet B A z)).im ∧
          (z - phi A (mdet B A z)).im ≤ edgeCup τ₀ τ * (z.im / √(|z.re - e| + z.im)))) ∧
    ∀ E : ℝ, |E - e| ≤ edgeTau τ₀ τ →
      (E ∈ F.support ↔ deriv (deriv (xtilde B A)) he * (E - e) ≤ 0) := by
  have hτ := H.tau_pos
  have hτ0 := H.tau0_pos
  have hT := edgeTau_pos hτ0 hτ
  refine ⟨⟨hT, edgeTau_le hτ0 hτ H.tau_le⟩, ?_, fun E hE => H.step5 hF (by linarith)⟩
  intro τ' _ hτ' z hz
  have hz3 := hz.2.2.1
  set q := √(|z.re - e| + z.im) with hq
  have hq0 : 0 < q := Real.sqrt_pos.mpr (by linarith [abs_nonneg (z.re - e)])
  set X' := z.im / q with hX'
  have hX'0 : 0 < X' := div_pos hz3 hq0
  have hlow := edgeLow_pos hτ0 hτ
  have hup := edgeUp_pos hτ
  have halo := edgeAlo_pos hτ0
  have haup := edgeAup_pos hτ0 hτ
  rcases le_or_gt z.im (edgeTau τ₀ τ) with hη | hη
  · -- Bounds near zero height.
    have hze : ‖z - e‖ < 2 * edgeTau τ₀ τ := by
      have h1 : ‖z - e‖ ^ 2 = (z.re - e) ^ 2 + z.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
        ring
      have h2 : (z.re - e) ^ 2 ≤ edgeTau τ₀ τ ^ 2 := by
        rw [← sq_abs (z.re - e)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hz.2.1.trans hτ') 2
      refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
      rw [h1]; nlinarith
    obtain ⟨b1, b2, ⟨b3, b3'⟩, b4, b5, b6, b7⟩ := H.step4 hz3 hze
    have hside := H.step5 hF (E := z.re) (by linarith [hz.2.1])
    have l1 : edgeClo τ₀ τ ≤ edgeLow τ₀ τ := (min_le_left _ _).trans
      (mul_le_of_le_one_right hlow.le (min_le_left _ _))
    have l2 : edgeClo τ₀ τ ≤ edgeAlo τ₀ * edgeLow τ₀ τ := (min_le_left _ _).trans (by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (min_le_right _ _) hlow.le)
    have u1 : edgeUp τ ≤ edgeCup τ₀ τ := (le_mul_of_one_le_right hup.le (le_max_left _ _)).trans
      (le_max_left _ _)
    have u2 : edgeAup τ₀ τ * edgeUp τ ≤ edgeCup τ₀ τ := le_trans (by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) hup.le) (le_max_left _ _)
    -- from `Im h` to `Im m`
    have conv : ∀ X : ℝ, 0 < X → edgeLow τ₀ τ * X ≤ (z - phi A (mdet B A z)).im ∧
        (z - phi A (mdet B A z)).im ≤ edgeUp τ * X →
        (edgeClo τ₀ τ * X ≤ (mdet B A z).im ∧ (mdet B A z).im ≤ edgeCup τ₀ τ * X) ∧
          edgeClo τ₀ τ * X ≤ (z - phi A (mdet B A z)).im ∧
          (z - phi A (mdet B A z)).im ≤ edgeCup τ₀ τ * X := by
      rintro X hX ⟨c1, c2⟩
      refine ⟨⟨?_, ?_⟩, (mul_le_mul_of_nonneg_right l1 hX.le).trans c1,
        c2.trans (mul_le_mul_of_nonneg_right u1 hX.le)⟩
      · calc _ ≤ edgeAlo τ₀ * edgeLow τ₀ τ * X := mul_le_mul_of_nonneg_right l2 hX.le
          _ = edgeAlo τ₀ * (edgeLow τ₀ τ * X) := by ring
          _ ≤ _ := (mul_le_mul_of_nonneg_left c1 halo.le).trans b6
      · calc _ ≤ edgeAup τ₀ τ * (edgeUp τ * X) :=
              b7.trans (mul_le_mul_of_nonneg_left c2 haup.le)
          _ = edgeAup τ₀ τ * edgeUp τ * X := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right u2 hX.le
    refine ⟨(add_le_add b1 b2).trans (le_max_left _ _),
      ⟨(mul_le_mul_of_nonneg_right l1 hq0.le).trans b3,
        b3'.trans (mul_le_mul_of_nonneg_right u1 hq0.le)⟩, fun hs => ?_, fun hs => ?_⟩
    · exact conv q hq0 (b4 (hside.mp hs))
    · exact conv X' hX'0 (b5 (not_le.mp fun h => hs (hside.mpr h)).le)
  · -- Bounds away from zero height.
    obtain ⟨b1, ⟨b2, b2'⟩, b3, ⟨b4, b4'⟩, ⟨b5, b5'⟩, b6, b6'⟩ := H.step6 hτ' hz hη
    set S := √(2 / τ) with hS
    have hS0 : 0 < S := by positivity
    have b5 : edgeTau τ₀ τ / S ≤ q := le_of_mul_le_mul_right b5 hS0
    have hH := imhH_pos hτ hτ0
    have hIl := imhLow_pos (ω := edgeTau τ₀ τ) hT hτ hτ0
    set v0 := min (edgeTau τ₀ τ) (imhLow (edgeTau τ₀ τ) τ τ₀) with hv0
    set V1 := max (imhH τ τ₀ + 4 * τ₀⁻¹ ^ 2) (τ₀⁻¹ / edgeTau τ₀ τ) with hV1
    have hv00 : 0 ≤ v0 := (lt_min hT hIl).le
    have hV10 : 0 ≤ V1 := le_trans (by positivity) (le_max_left _ _)
    have cmp : ∀ V X : ℝ, v0 ≤ V → V ≤ V1 → edgeTau τ₀ τ / S ≤ X → X ≤ S → 0 < X →
        edgeClo τ₀ τ * X ≤ V ∧ V ≤ edgeCup τ₀ τ * X := by
      intro V X h0 h1 hX0 hX1 hX
      obtain ⟨c1, c2⟩ := order_one_compare hv00 hV10 hT hS0 h0 h1 hX0 hX1
      exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) hX.le).trans c1,
        c2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hX.le)⟩
    have m1 : v0 ≤ (mdet B A z).im := (min_le_right _ _).trans b4
    have m2 : (mdet B A z).im ≤ V1 := b4'.trans (le_max_right _ _)
    have h1 : v0 ≤ (z - phi A (mdet B A z)).im := (min_le_left _ _).trans b2
    have h2 : (z - phi A (mdet B A z)).im ≤ V1 :=
      (b3.trans (le_add_of_nonneg_right (by positivity))).trans (le_max_left _ _)
    have h3 : (z - phi A (mdet B A z)).im ≤ ‖z - phi A (mdet B A z) - he‖ := by
      have := (le_abs_self _).trans (Complex.abs_im_le_norm (z - phi A (mdet B A z) - he))
      rwa [Complex.sub_im (z - phi A (mdet B A z)), Complex.ofReal_im, sub_zero] at this
    exact ⟨b1.trans (le_max_right _ _),
      cmp _ q (h1.trans h3) (b2'.trans (le_max_left _ _)) b5 b5' hq0,
      fun _ => ⟨cmp _ q m1 m2 b5 b5' hq0, cmp _ q h1 h2 b5 b5' hq0⟩,
      fun _ => ⟨cmp _ X' m1 m2 b6 b6' hX'0, cmp _ X' h1 h2 b6 b6' hX'0⟩⟩

/-- Near a regular endpoint, the support lies on the side opposite an adjacent open gap. -/
theorem regular_edge_side (H : EdgeData B A τ₀ τ e he) (hF : IsSpecMeasure B A F) {δ : ℝ}
    (hδ : 0 < δ) {E : ℝ} (hE : |E - e| ≤ edgeTau τ₀ τ) :
    ((∀ t ∈ Ioo e (e + δ), t ∉ F.support) → (E ∈ F.support ↔ E ≤ e)) ∧
      ((∀ t ∈ Ioo (e - δ) e, t ∉ F.support) → (E ∈ F.support ↔ e ≤ E)) :=
  ⟨fun h => (H.right_end hF hδ h).2 E hE, fun h => (H.left_end hF hδ h).2 E hE⟩

end Matrix

end AnisotropicLocalLaws
