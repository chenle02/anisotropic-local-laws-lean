import AnisotropicLocalLaws.Edge.EdgeBounds
import AnisotropicLocalLaws.Stieltjes.ClassicalLocation

/-! # Mass and classical locations near extreme edges

`EdgeData.mass_bounds` compares interval mass with the integral of a square root.
`EdgeData.right_index` relates classical locations to their distance from the upper edge.
`EdgeData.right_first` and `EdgeData.left_first` give the extreme location scale.
-/


open MeasureTheory Filter Set Topology
open AnisotropicLocalLaws.StieltjesTransform (stieltjes)
open scoped Matrix Matrix.Norms.L2Operator

namespace AnisotropicLocalLaws

/-- The lower constant: `cntLo √(κ+η) ≤ Im m` on the support side. -/
noncomputable def cntLo (τ₀ τ : ℝ) : ℝ := edgeAlo τ₀ * edgeLow τ₀ τ

/-- The upper constant: `Im m ≤ cntUp √(κ+η)`. -/
noncomputable def cntUp (τ₀ τ : ℝ) : ℝ := edgeAup τ₀ τ * edgeUp τ

/-- The coefficient in the lower mass bound on intervals at the classical location scale. -/
noncomputable def cntRate (τ₀ τ : ℝ) : ℝ :=
  cntLo τ₀ τ / (Real.pi * √2) * (3 * Real.pi / (4 * cntUp τ₀ τ)) ^ (1 / 3 : ℝ)

theorem cntLo_pos {τ₀ τ : ℝ} (h0 : 0 < τ₀) (h : 0 < τ) : 0 < cntLo τ₀ τ :=
  mul_pos (edgeAlo_pos h0) (edgeLow_pos h0 h)

theorem cntUp_pos {τ₀ τ : ℝ} (h0 : 0 < τ₀) (h : 0 < τ) : 0 < cntUp τ₀ τ :=
  mul_pos (edgeAup_pos h0 h) (edgeUp_pos h)

theorem cntRate_pos {τ₀ τ : ℝ} (h0 : 0 < τ₀) (h : 0 < τ) : 0 < cntRate τ₀ τ := by
  have h1 := cntLo_pos h0 h
  have h2 := cntUp_pos h0 h
  have h3 := Real.pi_pos
  unfold cntRate
  positivity

/-! ### Scalar scale comparisons -/

/-- `w ≍ nκ^{3/2}` from the two bounds of `w - 1/2`, `w ≥ 1`. -/
theorem index_scale {N c C K w : ℝ} (hw : 1 ≤ w)
    (h1 : N * (c / Real.pi) * (2 / 3 * K) ≤ w - 1 / 2)
    (h2 : w - 1 / 2 ≤ N * (C / Real.pi) * (2 / 3 * K)) :
    2 * c / (3 * Real.pi) * (N * K) ≤ w ∧ w ≤ 4 * C / (3 * Real.pi) * (N * K) := by
  have hpi := Real.pi_pos.ne'
  have e1 : 2 * c / (3 * Real.pi) * (N * K) = N * (c / Real.pi) * (2 / 3 * K) := by field_simp
  have e2 : 4 * C / (3 * Real.pi) * (N * K) = 2 * (N * (C / Real.pi) * (2 / 3 * K)) := by
    field_simp; ring
  rw [e1, e2]
  constructor <;> linarith

/-- The index upper bound gives a lower bound on `N*Δ*√κ` at
`Δ = N^ε * w^(-1/3) * N^(-2/3)`. -/
theorem gap_scale {N C κ w ε : ℝ} (hN : 0 < N) (hC : 0 < C) (hκ : 0 ≤ κ) (hw : 0 < w)
    (h : w ≤ 4 * C / (3 * Real.pi) * (N * κ ^ (3 / 2 : ℝ))) :
    (3 * Real.pi / (4 * C)) ^ (1 / 3 : ℝ) * N ^ ε ≤
      N * (N ^ ε * w ^ (-(1 / 3) : ℝ) * N ^ (-(2 / 3) : ℝ)) * √κ := by
  have hpi := Real.pi_pos
  set q := 3 * Real.pi / (4 * C) with hq
  have hq0 : 0 < q := by positivity
  have h1 : q * w ≤ N * κ ^ (3 / 2 : ℝ) := by
    calc q * w ≤ q * (4 * C / (3 * Real.pi) * (N * κ ^ (3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left h hq0.le
      _ = _ := by rw [hq]; field_simp
  have h2 : q ^ (1 / 3 : ℝ) * w ^ (1 / 3 : ℝ) ≤ N ^ (1 / 3 : ℝ) * √κ := by
    have h3 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [Real.mul_rpow hq0.le hw.le, Real.mul_rpow hN.le (by positivity), ← Real.rpow_mul hκ] at h3
    rw [Real.sqrt_eq_rpow]
    convert h3 using 3
    norm_num
  have e1 : N ^ (1 / 3 : ℝ) = N * N ^ (-(2 / 3) : ℝ) := by
    conv_rhs => rw [← Real.rpow_one_add' hN.le (by norm_num)]
    norm_num
  have e2 : w ^ (1 / 3 : ℝ) * w ^ (-(1 / 3) : ℝ) = 1 := by
    rw [← Real.rpow_add hw]; norm_num
  calc q ^ (1 / 3 : ℝ) * N ^ ε =
        (q ^ (1 / 3 : ℝ) * w ^ (1 / 3 : ℝ)) * (N ^ ε * w ^ (-(1 / 3) : ℝ)) := by
          linear_combination -(q ^ (1 / 3 : ℝ) * N ^ ε) * e2
    _ ≤ (N ^ (1 / 3 : ℝ) * √κ) * (N ^ ε * w ^ (-(1 / 3) : ℝ)) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by rw [e1]; ring

/-- `κ^{3/2} ≍ n⁻¹` gives `κ ≍ n^{-2/3}`. -/
theorem kappa_scale {N C c κ : ℝ} (hN : 0 < N) (hC : 0 < C) (hc : 0 < c) (hκ : 0 ≤ κ)
    (h1 : N * (c / Real.pi) * (2 / 3 * κ ^ (3 / 2 : ℝ)) ≤ 1 / 2)
    (h2 : 1 / 2 ≤ N * (C / Real.pi) * (2 / 3 * κ ^ (3 / 2 : ℝ))) :
    (3 * Real.pi / (4 * C)) ^ (2 / 3 : ℝ) * N ^ (-(2 / 3) : ℝ) ≤ κ ∧
      κ ≤ (3 * Real.pi / (4 * c)) ^ (2 / 3 : ℝ) * N ^ (-(2 / 3) : ℝ) := by
  have hpi := Real.pi_pos
  have e : (κ ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) = κ := by
    rw [← Real.rpow_mul hκ]; norm_num
  have g : ∀ q : ℝ, 0 < q → (3 * Real.pi / (4 * q)) ^ (2 / 3 : ℝ) * N ^ (-(2 / 3) : ℝ) =
      (3 * Real.pi / (4 * q) * N⁻¹) ^ (2 / 3 : ℝ) := by
    intro q hq
    rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_neg hN.le, Real.inv_rpow hN.le]
  rw [g C hC, g c hc]
  constructor
  · conv_rhs => rw [← e]
    refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
    rw [← div_eq_mul_inv, div_div, div_le_iff₀ (by positivity)]
    have : N * (C / Real.pi) * (2 / 3 * κ ^ (3 / 2 : ℝ)) =
      κ ^ (3 / 2 : ℝ) * (4 * C * N) / (6 * Real.pi) := by field_simp; ring
    rw [this, le_div_iff₀ (by positivity)] at h2
    linarith
  · conv_lhs => rw [← e]
    refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
    rw [← div_eq_mul_inv, div_div, le_div_iff₀ (by positivity)]
    have : N * (c / Real.pi) * (2 / 3 * κ ^ (3 / 2 : ℝ)) =
      κ ^ (3 / 2 : ℝ) * (4 * c * N) / (6 * Real.pi) := by field_simp; ring
    rw [this, div_le_iff₀ (by positivity)] at h1
    linarith

/-! ### Splitting tails -/

theorem Ici_split (F : Measure ℝ) [IsFiniteMeasure F] {x g : ℝ} (h : x ≤ g) :
    F.real (Ici x) = F.real (Icc x g) + F.real (Ioi g) := by
  rw [← Icc_union_Ioi_eq_Ici h, measureReal_union ?_ measurableSet_Ioi]
  exact Set.disjoint_left.mpr fun t h1 h2 => not_lt.mpr h1.2 h2

theorem Iic_split (F : Measure ℝ) [IsFiniteMeasure F] {x g : ℝ} (h : g ≤ x) :
    F.real (Iic x) = F.real (Iio g) + F.real (Icc g x) := by
  rw [← Iio_union_Icc_eq_Iic h, measureReal_union ?_ measurableSet_Icc]
  exact Set.disjoint_left.mpr fun t h1 h2 => not_lt.mpr h2.1 h1

theorem real_Iic_eq_Iio (F : Measure ℝ) [IsFiniteMeasure F] {x : ℝ} (hx : F.real {x} = 0) :
    F.real (Iic x) = F.real (Iio x) := by
  rw [Iic_split F le_rfl, Icc_self, hx, add_zero]

section Matrix
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ} {τ₀ τ e he : ℝ}

theorem EdgeData.isSpec (H : EdgeData B A τ₀ τ e he) : IsSpecMeasure B A (detLaw B A) := by
  obtain ⟨_, _⟩ := H.nonempty
  exact ⟨inferInstance, mdet_rep H.symm_B H.symm_A⟩

theorem EdgeData.card_pos (H : EdgeData B A τ₀ τ e he) :
    (0 : ℝ) < Fintype.card p ∧ (0 : ℝ) < Fintype.card n := by
  obtain ⟨_, _⟩ := H.nonempty
  exact ⟨by exact_mod_cast Fintype.card_pos, by exact_mod_cast Fintype.card_pos⟩

/-- **`Im m` near a regular edge**: `Im m(x+iη) ≤ C√(|x-e|+η)` on both sides, and `≥ c√(|x-e|+η)`
on the support side, for `|x-e| ≤ T`, `0 < η < T`. -/
theorem EdgeData.im_mdet_sqrt (H : EdgeData B A τ₀ τ e he) {x η : ℝ}
    (hx : |x - e| ≤ edgeTau τ₀ τ) (hη : 0 < η) (hη' : η < edgeTau τ₀ τ) :
    (mdet B A ((x : ℂ) + (η : ℂ) * Complex.I)).im ≤ cntUp τ₀ τ * √(|x - e| + η) ∧
      (deriv (deriv (xtilde B A)) he * (x - e) ≤ 0 →
        cntLo τ₀ τ * √(|x - e| + η) ≤ (mdet B A ((x : ℂ) + (η : ℂ) * Complex.I)).im) := by
  obtain ⟨p1, p2, p3⟩ := edge_point x η
  obtain ⟨-, -, -, b4, b5, b6, b7⟩ := H.step4 (z := (x : ℂ) + (η : ℂ) * Complex.I)
    (by rw [p2]; exact hη) (by linarith [p3 e hη])
  rw [p1, p2] at b4 b5
  have haup := edgeAup_pos H.tau0_pos H.tau_pos
  have halo := edgeAlo_pos H.tau0_pos
  have hup := edgeUp_pos H.tau_pos
  have hs : 0 < |x - e| + η := by linarith [abs_nonneg (x - e)]
  constructor
  · refine b7.trans ?_
    rw [cntUp, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ haup.le
    rcases le_total (deriv (deriv (xtilde B A)) he * (x - e)) 0 with h | h
    · exact (b4 h).2
    · refine (b5 h).2.trans (mul_le_mul_of_nonneg_left ?_ hup.le)
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hs), Real.mul_self_sqrt hs.le]
      linarith [abs_nonneg (x - e)]
  · intro h
    refine le_trans ?_ b6
    rw [cntLo, mul_assoc]
    exact mul_le_mul_of_nonneg_left (b4 h).1 halo.le

/-- The same for the transform of `F`: `y Im S_F = Im m`, `y = p/n`. -/
theorem EdgeData.im_stieltjes_eq (H : EdgeData B A τ₀ τ e he) (x : ℝ) {η : ℝ} (hη : 0 < η) :
    (stieltjes (detLaw B A) ((x : ℂ) + (η : ℂ) * Complex.I)).im =
      (mdet B A ((x : ℂ) + (η : ℂ) * Complex.I)).im / ((Fintype.card p : ℝ) / Fintype.card n) := by
  obtain ⟨h1, h2⟩ := H.card_pos
  rw [H.isSpec.rep _ (by simpa using hη), Complex.im_ofReal_mul, mul_div_cancel_left₀ _
    (by positivity)]
  rfl

/-- `F` has no atom within `T` of a regular edge. -/
theorem EdgeData.no_atom (H : EdgeData B A τ₀ τ e he) {x : ℝ} (hx : |x - e| ≤ edgeTau τ₀ τ) :
    (detLaw B A).real {x} = 0 := by
  obtain ⟨h1, h2⟩ := H.card_pos
  have hT := edgeTau_pos H.tau0_pos H.tau_pos
  have hC := cntUp_pos H.tau0_pos H.tau_pos
  refine atom_eq_zero_of_im_le _ (η₁ := edgeTau τ₀ τ) (C := cntUp τ₀ τ *
    √(|x - e| + edgeTau τ₀ τ) / ((Fintype.card p : ℝ) / Fintype.card n)) hT fun η h0 h3 => ?_
  rw [H.im_stieltjes_eq x h0]
  refine div_le_div_of_nonneg_right ((H.im_mdet_sqrt hx h0 h3).1.trans ?_) (by positivity)
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hC.le

/-- On the support side near a regular edge, interval mass is bounded above and below
by constants times the integral of the square root of the distance to the edge. -/
theorem EdgeData.mass_bounds (H : EdgeData B A τ₀ τ e he) {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Icc a b, |x - e| ≤ edgeTau τ₀ τ ∧ deriv (deriv (xtilde B A)) he * (x - e) ≤ 0) :
    Fintype.card n * (cntLo τ₀ τ / Real.pi) * (∫ x in a..b, √|x - e|) ≤
        Fintype.card p * (detLaw B A).real (Icc a b) ∧
      Fintype.card p * (detLaw B A).real (Icc a b) ≤
        Fintype.card n * (cntUp τ₀ τ / Real.pi) * ∫ x in a..b, √|x - e| := by
  obtain ⟨hp, hn⟩ := H.card_pos
  have hpi := Real.pi_pos
  have hT := edgeTau_pos H.tau0_pos H.tau_pos
  have hC := cntUp_pos H.tau0_pos H.tau_pos
  have hc := cntLo_pos H.tau0_pos H.tau_pos
  set y : ℝ := (Fintype.card p : ℝ) / Fintype.card n with hy
  have hy0 : 0 < y := by positivity
  have u := interval_mass_le (detLaw B A) (e := e) (C := cntUp τ₀ τ / y) hab hT (by positivity)
    fun x hx η h0 h1 => by
      rw [H.im_stieltjes_eq x h0, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (H.im_mdet_sqrt (h x hx).1 h0 h1).1 hy0.le
  have l := interval_mass_ge (detLaw B A) (e := e) (c := cntLo τ₀ τ / y) hab hT (by positivity)
    (fun x hx η h0 h1 => by
      rw [H.im_stieltjes_eq x h0, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right ((H.im_mdet_sqrt (h x hx).1 h0 h1).2 (h x hx).2) hy0.le)
    (H.no_atom (h a ⟨le_rfl, hab⟩).1) (H.no_atom (h b ⟨hab, le_rfl⟩).1)
  have e1 : ∀ q I : ℝ, Fintype.card n * (q / Real.pi) * I =
      (Fintype.card p : ℝ) / Real.pi * (q / y * I) := by
    intro q I; rw [hy]; field_simp
  have e2 : Fintype.card p * (detLaw B A).real (Icc a b) =
      (Fintype.card p : ℝ) / Real.pi * (Real.pi * (detLaw B A).real (Icc a b)) := by field_simp
  rw [e1, e1, e2]
  exact ⟨mul_le_mul_of_nonneg_left l (by positivity), mul_le_mul_of_nonneg_left u (by positivity)⟩

/-- Intervals at the specified classical location scale have mass at least a constant
times `n^ε` when they stay on the support side and away from the edge by at least `κ/2`. -/
theorem EdgeData.mass_rate (H : EdgeData B A τ₀ τ e he) {a b κ w ε : ℝ} (hκ : 0 ≤ κ) (hw : 0 < w)
    (hwκ : w ≤ 4 * cntUp τ₀ τ / (3 * Real.pi) * (Fintype.card n * κ ^ (3 / 2 : ℝ)))
    (hlen : b - a = (Fintype.card n : ℝ) ^ ε * w ^ (-(1 / 3) : ℝ) *
      (Fintype.card n : ℝ) ^ (-(2 / 3) : ℝ))
    (h : ∀ x ∈ Icc a b, |x - e| ≤ edgeTau τ₀ τ ∧ deriv (deriv (xtilde B A)) he * (x - e) ≤ 0)
    (hd : ∀ x ∈ Icc a b, κ / 2 ≤ |x - e|) :
    cntRate τ₀ τ * (Fintype.card n : ℝ) ^ ε ≤ Fintype.card p * (detLaw B A).real (Icc a b) := by
  obtain ⟨-, hn⟩ := H.card_pos
  have hpi := Real.pi_pos
  have hc := cntLo_pos H.tau0_pos H.tau_pos
  have hC := cntUp_pos H.tau0_pos H.tau_pos
  have hab : a ≤ b := by
    have : 0 ≤ b - a := by rw [hlen]; positivity
    linarith
  refine le_trans ?_ (H.mass_bounds hab h).1
  have h1 := mul_sqrt_le_integral (e := e) hab hd
  have h2 := gap_scale (ε := ε) hn hC hκ hw hwκ
  rw [← hlen] at h2
  have e1 : √(κ / 2) = √κ / √2 := Real.sqrt_div hκ 2
  rw [e1] at h1
  calc cntRate τ₀ τ * (Fintype.card n : ℝ) ^ ε
      = cntLo τ₀ τ / (Real.pi * √2) *
          ((3 * Real.pi / (4 * cntUp τ₀ τ)) ^ (1 / 3 : ℝ) * (Fintype.card n : ℝ) ^ ε) := by
        rw [cntRate]; ring
    _ ≤ cntLo τ₀ τ / (Real.pi * √2) * (Fintype.card n * (b - a) * √κ) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = Fintype.card n * (cntLo τ₀ τ / Real.pi) * ((b - a) * (√κ / √2)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

/-! ### The upper edge -/

/-- Beyond `e₊` there is no mass, and the support side is `x ≤ e₊`. -/
theorem EdgeData.right_side (H : EdgeData B A τ₀ τ e he)
    (hmax : IsGreatest (detLaw B A).support e) :
    (detLaw B A).real (Ioi e) = 0 ∧ 0 < deriv (deriv (xtilde B A)) he := by
  constructor
  · have h : detLaw B A (Ioi e) = 0 := measure_mono_null
      (fun x (hx : e < x) hm => not_le.mpr hx (hmax.2 hm)) Measure.measure_compl_support
    rw [measureReal_def, h, ENNReal.toReal_zero]
  · exact (H.right_end H.isSpec one_pos fun t ht hm => not_le.mpr ht.1 (hmax.2 hm)).1

/-- Square-root integral bounds for intervals immediately below the greatest support point. -/
theorem EdgeData.right_mass (H : EdgeData B A τ₀ τ e he)
    (hmax : IsGreatest (detLaw B A).support e) {a b : ℝ} (ha : e - edgeTau τ₀ τ ≤ a) (hab : a ≤ b)
    (hb : b ≤ e) :
    Fintype.card n * (cntLo τ₀ τ / Real.pi) * (∫ x in a..b, √|x - e|) ≤
        Fintype.card p * (detLaw B A).real (Icc a b) ∧
      Fintype.card p * (detLaw B A).real (Icc a b) ≤
        Fintype.card n * (cntUp τ₀ τ / Real.pi) * ∫ x in a..b, √|x - e| :=
  H.mass_bounds hab fun x hx => by
    refine ⟨abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2, edgeTau_pos H.tau0_pos H.tau_pos]⟩,
      mul_nonpos_of_nonneg_of_nonpos (H.right_side hmax).2.le (by linarith [hx.2])⟩

/-- The upper tail near the greatest support point has size `n*(e - x)^(3/2)` after
multiplication by the physical dimension. -/
theorem EdgeData.right_tail (H : EdgeData B A τ₀ τ e he)
    (hmax : IsGreatest (detLaw B A).support e) {x : ℝ} (hx : e - edgeTau τ₀ τ ≤ x) (hxe : x ≤ e) :
    Fintype.card n * (cntLo τ₀ τ / Real.pi) * (2 / 3 * (e - x) ^ (3 / 2 : ℝ)) ≤
        Fintype.card p * (detLaw B A).real (Ici x) ∧
      Fintype.card p * (detLaw B A).real (Ici x) ≤
        Fintype.card n * (cntUp τ₀ τ / Real.pi) * (2 / 3 * (e - x) ^ (3 / 2 : ℝ)) := by
  have h := H.right_mass hmax hx hxe le_rfl
  rwa [integral_sqrt_right hxe, ← add_zero ((detLaw B A).real (Icc x e)), ← (H.right_side hmax).1,
    ← Ici_split _ hxe] at h

/-- The upper-tail quantile identity and index bounds in terms of distance to the upper edge. -/
theorem EdgeData.right_index (H : EdgeData B A τ₀ τ e he)
    (hmax : IsGreatest (detLaw B A).support e) {j : ℕ} (hj : 1 ≤ j) (hjp : j ≤ Fintype.card p)
    (hγ : e - edgeTau τ₀ τ ≤ classLoc (detLaw B A) (Fintype.card p) j) :
    classLoc (detLaw B A) (Fintype.card p) j ≤ e ∧
      Fintype.card p * (detLaw B A).real (Ici (classLoc (detLaw B A) (Fintype.card p) j)) =
        (j : ℝ) - 1 / 2 ∧
      2 * cntLo τ₀ τ / (3 * Real.pi) * (Fintype.card n *
        (e - classLoc (detLaw B A) (Fintype.card p) j) ^ (3 / 2 : ℝ)) ≤ j ∧
      (j : ℝ) ≤ 4 * cntUp τ₀ τ / (3 * Real.pi) * (Fintype.card n *
        (e - classLoc (detLaw B A) (Fintype.card p) j) ^ (3 / 2 : ℝ)) := by
  obtain ⟨_, _⟩ := H.nonempty
  obtain ⟨R, hR⟩ := detLaw_compact H.symm_B H.symm_A
  have hT := edgeTau_pos H.tau0_pos H.tau_pos
  have hle := le_of_tail hj (H.right_side hmax).1 (classLoc_mem hR hj hjp)
  have hq := classLoc_eq hR hj hjp (H.no_atom (abs_le.mpr ⟨by linarith, by linarith⟩))
  have ht := H.right_tail hmax hγ hle
  rw [hq] at ht
  exact ⟨hle, hq, index_scale (by exact_mod_cast hj) ht.1 ht.2⟩

/-- Lower mass bounds on either side of an upper-edge classical location, with the
corresponding changes in upper-tail mass. -/
theorem EdgeData.right_mass_lower (H : EdgeData B A τ₀ τ e he)
    (hmax : IsGreatest (detLaw B A).support e) {j : ℕ} (hj : 1 ≤ j) (hjp : j ≤ Fintype.card p)
    (hγ : e - edgeTau τ₀ τ ≤ classLoc (detLaw B A) (Fintype.card p) j) {ε Δ : ℝ}
    (hΔ : Δ = (Fintype.card n : ℝ) ^ ε * (j : ℝ) ^ (-(1 / 3) : ℝ) *
      (Fintype.card n : ℝ) ^ (-(2 / 3) : ℝ)) :
    (e - edgeTau τ₀ τ ≤ classLoc (detLaw B A) (Fintype.card p) j - Δ →
      cntRate τ₀ τ * (Fintype.card n : ℝ) ^ ε ≤ Fintype.card p * (detLaw B A).real
          (Icc (classLoc (detLaw B A) (Fintype.card p) j - Δ)
            (classLoc (detLaw B A) (Fintype.card p) j)) ∧
        (j : ℝ) - 1 / 2 + cntRate τ₀ τ * (Fintype.card n : ℝ) ^ ε ≤ Fintype.card p *
          (detLaw B A).real (Ici (classLoc (detLaw B A) (Fintype.card p) j - Δ))) ∧
    (Δ ≤ (e - classLoc (detLaw B A) (Fintype.card p) j) / 2 →
      cntRate τ₀ τ * (Fintype.card n : ℝ) ^ ε ≤ Fintype.card p * (detLaw B A).real
          (Icc (classLoc (detLaw B A) (Fintype.card p) j)
            (classLoc (detLaw B A) (Fintype.card p) j + Δ)) ∧
        Fintype.card p * (detLaw B A).real (Ici (classLoc (detLaw B A) (Fintype.card p) j + Δ)) ≤
          (j : ℝ) - 1 / 2 - cntRate τ₀ τ * (Fintype.card n : ℝ) ^ ε) := by
  obtain ⟨hp, hn⟩ := H.card_pos
  obtain ⟨hle, hq, -, hup⟩ := H.right_index hmax hj hjp hγ
  have hT := edgeTau_pos H.tau0_pos H.tau_pos
  have ha := (H.right_side hmax).2.le
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hΔ0 : 0 ≤ Δ := by rw [hΔ]; positivity
  set g := classLoc (detLaw B A) (Fintype.card p) j with hg
  have hatom : ∀ x, e - edgeTau τ₀ τ ≤ x → x ≤ e → (detLaw B A).real {x} = 0 := fun x h1 h2 =>
    H.no_atom (abs_le.mpr ⟨by linarith, by linarith⟩)
  constructor
  · intro h
    have key := H.mass_rate (a := g - Δ) (b := g) (ε := ε) (sub_nonneg.mpr hle) hj0 hup
      (by rw [← hΔ]; ring)
      (fun x hx => ⟨abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩,
        mul_nonpos_of_nonneg_of_nonpos ha (by linarith [hx.2])⟩)
      (fun x hx => by rw [abs_of_nonpos (by linarith [hx.2])]; linarith [hx.2])
    refine ⟨key, ?_⟩
    rw [Ici_split (detLaw B A) (show g - Δ ≤ g by linarith), ← real_Ici_eq_Ioi (hatom g hγ hle),
      mul_add, hq]
    linarith
  · intro h
    have key := H.mass_rate (a := g) (b := g + Δ) (ε := ε) (sub_nonneg.mpr hle) hj0 hup
      (by rw [← hΔ]; ring)
      (fun x hx => ⟨abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩,
        mul_nonpos_of_nonneg_of_nonpos ha (by linarith [hx.2])⟩)
      (fun x hx => by rw [abs_of_nonpos (by linarith [hx.2])]; linarith [hx.2])
    refine ⟨key, ?_⟩
    have hs := Ici_split (detLaw B A) (show g ≤ g + Δ by linarith)
    rw [← real_Ici_eq_Ioi (hatom (g + Δ) (by linarith) (by linarith))] at hs
    rw [hs, mul_add] at hq
    linarith

/-- The first classical location lies near the upper edge, has tail mass `1/(2*p)`,
and is separated from the edge on the scale `n^(-2/3)` under the stated mass condition. -/
theorem EdgeData.right_first (H : EdgeData B A τ₀ τ e he)
    (hmax : IsGreatest (detLaw B A).support e) {s : ℝ} (hs : 0 < s) (hsT : s ≤ edgeTau τ₀ τ)
    (hn : 1 / 2 < Fintype.card n * (cntLo τ₀ τ / Real.pi) * (2 / 3 * s ^ (3 / 2 : ℝ))) :
    (e - s ≤ classLoc (detLaw B A) (Fintype.card p) 1 ∧
      classLoc (detLaw B A) (Fintype.card p) 1 ≤ e) ∧
    Fintype.card p * (detLaw B A).real (Icc (classLoc (detLaw B A) (Fintype.card p) 1) e) = 1 / 2 ∧
    (3 * Real.pi / (4 * cntUp τ₀ τ)) ^ (2 / 3 : ℝ) * (Fintype.card n : ℝ) ^ (-(2 / 3) : ℝ) ≤
      e - classLoc (detLaw B A) (Fintype.card p) 1 ∧
    e - classLoc (detLaw B A) (Fintype.card p) 1 ≤
      (3 * Real.pi / (4 * cntLo τ₀ τ)) ^ (2 / 3 : ℝ) * (Fintype.card n : ℝ) ^ (-(2 / 3) : ℝ) := by
  obtain ⟨_, _⟩ := H.nonempty
  obtain ⟨R, hR⟩ := detLaw_compact H.symm_B H.symm_A
  have ht := (H.right_tail hmax (x := e - s) (by linarith) (by linarith)).1
  rw [sub_sub_cancel] at ht
  have h1 : e - s ≤ classLoc (detLaw B A) (Fintype.card p) 1 :=
    le_classLoc hR le_rfl (by push_cast; linarith)
  have hp1 : 1 ≤ Fintype.card p := Fintype.card_pos
  obtain ⟨h2, h3, -, -⟩ := H.right_index hmax le_rfl hp1 (by linarith)
  have h4 := H.right_tail hmax (x := classLoc (detLaw B A) (Fintype.card p) 1) (by linarith) h2
  rw [h3] at h4
  have h5 : ((1 : ℕ) : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h5] at h3 h4
  refine ⟨⟨h1, h2⟩, ?_, kappa_scale H.card_pos.2 (cntUp_pos H.tau0_pos H.tau_pos)
    (cntLo_pos H.tau0_pos H.tau_pos) (sub_nonneg.mpr h2) h4.1 h4.2⟩
  rw [← h3, Ici_split _ h2, (H.right_side hmax).1, add_zero]

/-! ### The lower edge -/

/-- Below `e₋` there is no mass, and the support side is `x ≥ e₋`. -/
theorem EdgeData.left_side (H : EdgeData B A τ₀ τ e he)
    (hmin : IsLeast (detLaw B A).support e) :
    (detLaw B A).real (Iio e) = 0 ∧ deriv (deriv (xtilde B A)) he < 0 := by
  constructor
  · have h : detLaw B A (Iio e) = 0 := measure_mono_null
      (fun x (hx : x < e) hm => not_le.mpr hx (hmin.2 hm)) Measure.measure_compl_support
    rw [measureReal_def, h, ENNReal.toReal_zero]
  · exact (H.left_end H.isSpec one_pos fun t ht hm => not_le.mpr ht.2 (hmin.2 hm)).1

/-- Square-root integral bounds for intervals immediately above the least support point. -/
theorem EdgeData.left_mass (H : EdgeData B A τ₀ τ e he)
    (hmin : IsLeast (detLaw B A).support e) {a b : ℝ} (ha : e ≤ a) (hab : a ≤ b)
    (hb : b ≤ e + edgeTau τ₀ τ) :
    Fintype.card n * (cntLo τ₀ τ / Real.pi) * (∫ x in a..b, √|x - e|) ≤
        Fintype.card p * (detLaw B A).real (Icc a b) ∧
      Fintype.card p * (detLaw B A).real (Icc a b) ≤
        Fintype.card n * (cntUp τ₀ τ / Real.pi) * ∫ x in a..b, √|x - e| :=
  H.mass_bounds hab fun x hx => by
    refine ⟨abs_le.mpr ⟨by linarith [hx.1, edgeTau_pos H.tau0_pos H.tau_pos], by linarith [hx.2]⟩,
      mul_nonpos_of_nonpos_of_nonneg (H.left_side hmin).2.le (by linarith [hx.1])⟩

/-- **The tail at `e₋`**: `pF((-∞,x]) ≍ n(x-e₋)^{3/2}` for `e₋ ≤ x ≤ e₋+T`. -/
theorem EdgeData.left_tail (H : EdgeData B A τ₀ τ e he)
    (hmin : IsLeast (detLaw B A).support e) {x : ℝ} (hx : x ≤ e + edgeTau τ₀ τ) (hxe : e ≤ x) :
    Fintype.card n * (cntLo τ₀ τ / Real.pi) * (2 / 3 * (x - e) ^ (3 / 2 : ℝ)) ≤
        Fintype.card p * (detLaw B A).real (Iic x) ∧
      Fintype.card p * (detLaw B A).real (Iic x) ≤
        Fintype.card n * (cntUp τ₀ τ / Real.pi) * (2 / 3 * (x - e) ^ (3 / 2 : ℝ)) := by
  have h := H.left_mass hmin le_rfl hxe hx
  rwa [integral_sqrt_left hxe, ← zero_add ((detLaw B A).real (Icc e x)), ← (H.left_side hmin).1,
    ← Iic_split _ hxe] at h

/-- The lower-tail quantile identity and index bounds in terms of distance to the lower edge. -/
theorem EdgeData.left_index (H : EdgeData B A τ₀ τ e he)
    (hmin : IsLeast (detLaw B A).support e) {j : ℕ} (hj : 1 ≤ j) (hjp : j ≤ Fintype.card p)
    (hγ : classLoc (detLaw B A) (Fintype.card p) j ≤ e + edgeTau τ₀ τ) :
    e ≤ classLoc (detLaw B A) (Fintype.card p) j ∧
      Fintype.card p * (detLaw B A).real (Iic (classLoc (detLaw B A) (Fintype.card p) j)) =
        ((Fintype.card p : ℝ) + 1 - j) - 1 / 2 ∧
      2 * cntLo τ₀ τ / (3 * Real.pi) * (Fintype.card n *
        (classLoc (detLaw B A) (Fintype.card p) j - e) ^ (3 / 2 : ℝ)) ≤
          (Fintype.card p : ℝ) + 1 - j ∧
      (Fintype.card p : ℝ) + 1 - j ≤ 4 * cntUp τ₀ τ / (3 * Real.pi) * (Fintype.card n *
        (classLoc (detLaw B A) (Fintype.card p) j - e) ^ (3 / 2 : ℝ)) := by
  obtain ⟨_, _⟩ := H.nonempty
  obtain ⟨R, hR⟩ := detLaw_compact H.symm_B H.symm_A
  have hT := edgeTau_pos H.tau0_pos H.tau_pos
  have hjp' : (j : ℝ) ≤ Fintype.card p := by exact_mod_cast hjp
  have h1 : (detLaw B A).real (Ici e) = 1 := by
    rw [← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio, (H.left_side hmin).1, sub_zero]
  have hle : e ≤ classLoc (detLaw B A) (Fintype.card p) j :=
    le_classLoc hR hj (by rw [h1]; linarith)
  have hq := classLoc_eq_left hR hj hjp (H.no_atom (abs_le.mpr ⟨by linarith, by linarith⟩))
  have ht := H.left_tail hmin hγ hle
  rw [hq] at ht
  exact ⟨hle, hq, index_scale (by linarith) ht.1 ht.2⟩

/-- Lower mass bounds on either side of a lower-edge classical location, with the
corresponding changes in lower-tail mass. -/
theorem EdgeData.left_mass_lower (H : EdgeData B A τ₀ τ e he)
    (hmin : IsLeast (detLaw B A).support e) {j : ℕ} (hj : 1 ≤ j) (hjp : j ≤ Fintype.card p)
    (hγ : classLoc (detLaw B A) (Fintype.card p) j ≤ e + edgeTau τ₀ τ) {ε Δ : ℝ}
    (hΔ : Δ = (Fintype.card n : ℝ) ^ ε * ((Fintype.card p : ℝ) + 1 - j) ^ (-(1 / 3) : ℝ) *
      (Fintype.card n : ℝ) ^ (-(2 / 3) : ℝ)) :
    (classLoc (detLaw B A) (Fintype.card p) j + Δ ≤ e + edgeTau τ₀ τ →
      cntRate τ₀ τ * (Fintype.card n : ℝ) ^ ε ≤ Fintype.card p * (detLaw B A).real
          (Icc (classLoc (detLaw B A) (Fintype.card p) j)
            (classLoc (detLaw B A) (Fintype.card p) j + Δ)) ∧
        ((Fintype.card p : ℝ) + 1 - j) - 1 / 2 + cntRate τ₀ τ * (Fintype.card n : ℝ) ^ ε ≤
          Fintype.card p *
            (detLaw B A).real (Iic (classLoc (detLaw B A) (Fintype.card p) j + Δ))) ∧
    (Δ ≤ (classLoc (detLaw B A) (Fintype.card p) j - e) / 2 →
      cntRate τ₀ τ * (Fintype.card n : ℝ) ^ ε ≤ Fintype.card p * (detLaw B A).real
          (Icc (classLoc (detLaw B A) (Fintype.card p) j - Δ)
            (classLoc (detLaw B A) (Fintype.card p) j)) ∧
        Fintype.card p * (detLaw B A).real (Iic (classLoc (detLaw B A) (Fintype.card p) j - Δ)) ≤
          ((Fintype.card p : ℝ) + 1 - j) - 1 / 2 -
            cntRate τ₀ τ * (Fintype.card n : ℝ) ^ ε) := by
  obtain ⟨hp, hn⟩ := H.card_pos
  obtain ⟨hle, hq, -, hup⟩ := H.left_index hmin hj hjp hγ
  have hT := edgeTau_pos H.tau0_pos H.tau_pos
  have ha := (H.left_side hmin).2.le
  have hjp' : (j : ℝ) ≤ Fintype.card p := by exact_mod_cast hjp
  have hj0 : (0 : ℝ) < (Fintype.card p : ℝ) + 1 - j := by linarith
  have hΔ0 : 0 ≤ Δ := by rw [hΔ]; positivity
  set g := classLoc (detLaw B A) (Fintype.card p) j with hg
  have hatom : ∀ x, e ≤ x → x ≤ e + edgeTau τ₀ τ → (detLaw B A).real {x} = 0 := fun x h1 h2 =>
    H.no_atom (abs_le.mpr ⟨by linarith, by linarith⟩)
  constructor
  · intro h
    have key := H.mass_rate (a := g) (b := g + Δ) (ε := ε) (sub_nonneg.mpr hle) hj0 hup
      (by rw [← hΔ]; ring)
      (fun x hx => ⟨abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩,
        mul_nonpos_of_nonpos_of_nonneg ha (by linarith [hx.1])⟩)
      (fun x hx => by rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.1])
    refine ⟨key, ?_⟩
    rw [Iic_split (detLaw B A) (show g ≤ g + Δ by linarith),
      ← real_Iic_eq_Iio _ (hatom g hle hγ), mul_add, hq]
    linarith
  · intro h
    have key := H.mass_rate (a := g - Δ) (b := g) (ε := ε) (sub_nonneg.mpr hle) hj0 hup
      (by rw [← hΔ]; ring)
      (fun x hx => ⟨abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩,
        mul_nonpos_of_nonpos_of_nonneg ha (by linarith [hx.1])⟩)
      (fun x hx => by rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.1])
    refine ⟨key, ?_⟩
    have hs := Iic_split (detLaw B A) (show g - Δ ≤ g by linarith)
    rw [← real_Iic_eq_Iio _ (hatom (g - Δ) (by linarith) (by linarith))] at hs
    rw [hs, mul_add] at hq
    linarith

/-- The last classical location lies near the lower edge, has lower mass `1/(2*p)`,
and is separated from the edge on the scale `n^(-2/3)` under the stated mass condition. -/
theorem EdgeData.left_first (H : EdgeData B A τ₀ τ e he)
    (hmin : IsLeast (detLaw B A).support e) {s : ℝ} (hs : 0 < s) (hsT : s ≤ edgeTau τ₀ τ)
    (hn : 1 / 2 < Fintype.card n * (cntLo τ₀ τ / Real.pi) * (2 / 3 * s ^ (3 / 2 : ℝ))) :
    (e ≤ classLoc (detLaw B A) (Fintype.card p) (Fintype.card p) ∧
      classLoc (detLaw B A) (Fintype.card p) (Fintype.card p) ≤ e + s) ∧
    Fintype.card p * (detLaw B A).real
      (Icc e (classLoc (detLaw B A) (Fintype.card p) (Fintype.card p))) = 1 / 2 ∧
    (3 * Real.pi / (4 * cntUp τ₀ τ)) ^ (2 / 3 : ℝ) * (Fintype.card n : ℝ) ^ (-(2 / 3) : ℝ) ≤
      classLoc (detLaw B A) (Fintype.card p) (Fintype.card p) - e ∧
    classLoc (detLaw B A) (Fintype.card p) (Fintype.card p) - e ≤
      (3 * Real.pi / (4 * cntLo τ₀ τ)) ^ (2 / 3 : ℝ) * (Fintype.card n : ℝ) ^ (-(2 / 3) : ℝ) := by
  obtain ⟨_, _⟩ := H.nonempty
  obtain ⟨R, hR⟩ := detLaw_compact H.symm_B H.symm_A
  have ht := (H.left_tail hmin (x := e + s) (by linarith) (by linarith)).1
  rw [add_sub_cancel_left] at ht
  have hp1 : 1 ≤ Fintype.card p := Fintype.card_pos
  have h0 : (detLaw B A).real {e + s} = 0 :=
    H.no_atom (by rw [add_sub_cancel_left, abs_of_pos hs]; exact hsT)
  have h1 : classLoc (detLaw B A) (Fintype.card p) (Fintype.card p) ≤ e + s := by
    refine classLoc_le hR hp1 le_rfl ?_
    rw [← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio, ← real_Iic_eq_Iio _ h0]
    linarith
  obtain ⟨h2, h3, -, -⟩ := H.left_index hmin hp1 le_rfl (by linarith)
  have h4 := H.left_tail hmin (x := classLoc (detLaw B A) (Fintype.card p) (Fintype.card p))
    (by linarith) h2
  rw [h3] at h4
  have h5 : (Fintype.card p : ℝ) + 1 - (Fintype.card p : ℕ) - 1 / 2 = 1 / 2 := by ring
  rw [h5] at h3 h4
  refine ⟨⟨h2, h1⟩, ?_, kappa_scale H.card_pos.2 (cntUp_pos H.tau0_pos H.tau_pos)
    (cntLo_pos H.tau0_pos H.tau_pos) (sub_nonneg.mpr h2) h4.1 h4.2⟩
  rw [← h3, Iic_split _ h2, (H.left_side hmin).1, zero_add]

end Matrix

end AnisotropicLocalLaws
