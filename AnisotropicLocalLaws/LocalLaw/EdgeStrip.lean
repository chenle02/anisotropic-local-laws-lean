import AnisotropicLocalLaws.BoundedSupport.EdgeLaw
import AnisotropicLocalLaws.Component.BulkLowerBound
import AnisotropicLocalLaws.LocalLaw.ExteriorAnisotropic

/-! # Deterministic estimates on extended edge strips

`imh_bounds` bounds resolvents and the stability factor when Im h is positive.
`high_bounds` specializes these estimates to heights at least one.
`EdgeStripPt` describes the strip up to height ε⁻¹.
`EdgeData.strip_MR` and the accompanying estimates bound resolvents, Im m,
and the stability factor throughout this strip.
-/

open MeasureTheory Filter Metric Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators Topology

namespace AnisotropicLocalLaws

variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ} {τ₀ τ ε τ' e he : ℝ} {z : ℂ}

/-- Under matrix norm and aspect ratio bounds, a lower bound `Im h ≥ ω` gives
upper bounds for the resolvent norms and |m| and lower bounds for Im m and stability. -/
theorem imh_bounds [Nonempty p] [Nonempty n] (hB : Bᵀ = B) (hA : Aᵀ = A) (h0 : 0 < τ₀)
    (h01 : τ₀ ≤ 1) (hnA : ‖cx A‖ ≤ τ₀⁻¹) (hnB : ‖cx B‖ ≤ τ₀⁻¹)
    (hyL : τ₀ ≤ (Fintype.card p : ℝ) / Fintype.card n)
    (hyU : (Fintype.card p : ℝ) / Fintype.card n ≤ τ₀⁻¹) {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω ≤ 1)
    (hε : 0 < ε) (hz0 : 0 < z.im) (hzn : ‖z‖ ≤ 2 * ε⁻¹)
    (hω : ω ≤ (z - phi A (mdet B A z)).im) :
    ‖Mof B z (phi A (mdet B A z))‖ + ‖Rof A (mdet B A z)‖ ≤ imhUp ω ε τ₀ ∧
      imhLow ω ε τ₀ ≤ (mdet B A z).im ∧ ‖mdet B A z‖ ≤ 1 / (τ₀ * ω) ∧
      cDbulk ω ε τ₀ ≤
        ‖1 - Sfac1 B A z (mdet B A z) (mdet B A z) * Sfac2 A (mdet B A z) (mdet B A z)‖ := by
  obtain ⟨-, hm, -, -, -⟩ := global_bounds hB hA hz0 h0 h01 hnA hnB hyL hyU
  obtain ⟨hMR, hml⟩ := Imh_criterion hB hA h0 h01 hnA hnB hyL hyU hω0 hω1 hε hz0 hzn hω
  have hs := mdet_spec hB hA hz0
  have hmain := im_mul_im_le_D hB hA hz0 hs.1 hs.2 (isUnit_one_add_smul hA hs.1)
    (isUnit_Mof_of_im hB hA hz0 hs.1)
  set m := mdet B A z
  set y : ℝ := (Fintype.card p : ℝ) / Fintype.card n
  have hy0 : 0 ≤ y := by positivity
  have hm' : ‖m‖ ≤ 1 / (τ₀ * ω) := by
    refine hm.trans ?_
    calc y / (z - phi A m).im ≤ τ₀⁻¹ / ω := by gcongr
      _ = _ := by field_simp
  refine ⟨hMR, hml, hm', ?_⟩
  set D := ‖1 - Sfac1 B A z m m * Sfac2 A m m‖
  have hD : 0 ≤ D := norm_nonneg _
  have h1 : imhLow ω ε τ₀ * ω ≤ 2 * τ₀⁻¹ * (1 + 1 / (τ₀ * ω) * τ₀⁻¹) ^ 2 * D := by
    calc imhLow ω ε τ₀ * ω ≤ m.im * (z - phi A m).im := mul_le_mul hml hω hω0.le hs.1.le
      _ ≤ 2 * y * (1 + ‖m‖ * ‖cx A‖) ^ 2 * D := hmain
      _ ≤ _ := by gcongr
  rw [cDbulk, div_le_iff₀ (by positivity)]
  calc imhLow ω ε τ₀ * ω * τ₀ ≤ 2 * τ₀⁻¹ * (1 + 1 / (τ₀ * ω) * τ₀⁻¹) ^ 2 * D * τ₀ :=
        mul_le_mul_of_nonneg_right h1 h0.le
    _ = _ := by field_simp

/-- `imh_bounds` at `η ≥ 1`, where `Im h ≥ η ≥ 1`. -/
theorem high_bounds [Nonempty p] [Nonempty n] (hB : Bᵀ = B) (hA : Aᵀ = A) (h0 : 0 < τ₀)
    (h01 : τ₀ ≤ 1) (hnA : ‖cx A‖ ≤ τ₀⁻¹) (hnB : ‖cx B‖ ≤ τ₀⁻¹)
    (hyL : τ₀ ≤ (Fintype.card p : ℝ) / Fintype.card n)
    (hyU : (Fintype.card p : ℝ) / Fintype.card n ≤ τ₀⁻¹) (hε : 0 < ε) (hz : 1 ≤ z.im)
    (hzn : ‖z‖ ≤ 2 * ε⁻¹) :
    ‖Mof B z (phi A (mdet B A z))‖ + ‖Rof A (mdet B A z)‖ ≤ imhUp 1 ε τ₀ ∧
      imhLow 1 ε τ₀ ≤ (mdet B A z).im ∧ ‖mdet B A z‖ ≤ τ₀⁻¹ ∧
      cDbulk 1 ε τ₀ ≤
        ‖1 - Sfac1 B A z (mdet B A z) (mdet B A z) * Sfac2 A (mdet B A z) (mdet B A z)‖ := by
  have hz0 : 0 < z.im := by linarith
  have hh := (global_bounds hB hA hz0 h0 h01 hnA hnB hyL hyU).1
  obtain ⟨h1, h2, h3, h4⟩ := imh_bounds hB hA h0 h01 hnA hnB hyL hyU one_pos le_rfl hε hz0 hzn
    (hz.trans hh)
  exact ⟨h1, h2, by simpa using h3, h4⟩

/-- The strip `|E| ≤ τ⁻¹`, `|E - e| ≤ τ′`, `0 < η ≤ ε⁻¹`. -/
def EdgeStripPt (ε τ τ' e : ℝ) : Set ℂ :=
  {z | |z.re| ≤ τ⁻¹ ∧ |z.re - e| ≤ τ' ∧ 0 < z.im ∧ z.im ≤ ε⁻¹}

theorem EdgeStripPt.norm_le (hε : 0 < ε) (hετ : ε ≤ τ) (hz : z ∈ EdgeStripPt ε τ τ' e) :
    ‖z‖ ≤ 2 * ε⁻¹ := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [abs_of_pos hz.2.2.1]
  linarith [hz.1, hz.2.2.2, inv_anti₀ hε hετ]

/-- `Θ̃^edge` or `η ≥ 1`. -/
theorem EdgeStripPt.cases (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hz : z ∈ EdgeStripPt ε τ τ' e) :
    z ∈ ThetaEdge τ τ' e ∨ 1 ≤ z.im := by
  rcases le_or_gt z.im τ⁻¹ with h | h
  · exact Or.inl ⟨hz.1, hz.2.1, hz.2.2.1, h⟩
  · exact Or.inr (((one_le_inv₀ hτ).mpr hτ1).trans h.le)

/-- `high_bounds` under `EdgeData`. -/
theorem EdgeData.high (H : EdgeData B A τ₀ τ e he) (hε : 0 < ε) (hz : 1 ≤ z.im)
    (hzn : ‖z‖ ≤ 2 * ε⁻¹) :
    ‖Mof B z (phi A (mdet B A z))‖ + ‖Rof A (mdet B A z)‖ ≤ imhUp 1 ε τ₀ ∧
      imhLow 1 ε τ₀ ≤ (mdet B A z).im ∧ ‖mdet B A z‖ ≤ τ₀⁻¹ ∧
      cDbulk 1 ε τ₀ ≤
        ‖1 - Sfac1 B A z (mdet B A z) (mdet B A z) * Sfac2 A (mdet B A z) (mdet B A z)‖ := by
  obtain ⟨_, _⟩ := H.nonempty
  exact high_bounds H.symm_B H.symm_A H.tau0_pos H.tau0_le (by rw [norm_cx]; exact H.norm_A)
    (by rw [norm_cx]; exact H.norm_B) H.aspect_low H.aspect_up hε hz hzn

/-- The bound of `‖M‖ + ‖R‖` on the strip. -/
noncomputable def stripCM (ε τ₀ τ : ℝ) : ℝ := max (edgeCM τ₀ τ) (imhUp 1 ε τ₀)

/-- The constant of `c η ≤ Im m` on the strip. -/
noncomputable def stripClo (ε τ₀ τ : ℝ) : ℝ :=
  min (edgeClo τ₀ τ / √(2 / τ)) (imhLow 1 ε τ₀ * ε)

/-- The constant of `Im m ≤ C √(κ + η)` on the strip. -/
noncomputable def stripCup (τ₀ τ : ℝ) : ℝ := max (edgeCup τ₀ τ) τ₀⁻¹

/-- The lower bound of `|D|` away from the edge on the strip. -/
noncomputable def stripCD (ε τ₀ τ : ℝ) : ℝ := min (edgeCD τ₀ τ) (cDbulk 1 ε τ₀)

theorem stripClo_pos (hε : 0 < ε) (h0 : 0 < τ₀) (hτ : 0 < τ) : 0 < stripClo ε τ₀ τ :=
  lt_min (div_pos (edgeClo_pos h0 hτ) (by positivity)) (mul_pos (imhLow_pos one_pos hε h0) hε)

theorem stripCup_pos (hτ : 0 < τ) : 0 < stripCup τ₀ τ := lt_max_of_lt_left (edgeCup_pos hτ)

theorem stripCD_pos (hε : 0 < ε) (h0 : 0 < τ₀) (hτ : 0 < τ) : 0 < stripCD ε τ₀ τ :=
  lt_min (edgeCD_pos h0 hτ) (cDbulk_pos one_pos hε h0)

/-- **`‖M‖ + ‖R‖ ≤ C`** on the strip. -/
theorem EdgeData.strip_MR (H : EdgeData B A τ₀ τ e he) (hε : 0 < ε) (hετ : ε ≤ τ)
    (hτ' : τ' ≤ edgeTau τ₀ τ) (hz : z ∈ EdgeStripPt ε τ τ' e) :
    ‖Mof B z (phi A (mdet B A z))‖ + ‖Rof A (mdet B A z)‖ ≤ stripCM ε τ₀ τ := by
  rcases EdgeStripPt.cases H.tau_pos H.tau_le hz with h | h
  · obtain ⟨_, _⟩ := H.nonempty
    obtain ⟨F, hF⟩ := exists_specMeasure H.symm_B H.symm_A
    exact ((regular_edge_bounds H hF).2.1 _ (edgeTau_pos H.tau0_pos H.tau_pos) le_rfl z
      ⟨h.1, h.2.1.trans hτ', h.2.2⟩).1.trans (le_max_left _ _)
  · exact (H.high hε h (EdgeStripPt.norm_le hε hετ hz)).1.trans (le_max_right _ _)

/-- **`c η ≤ Im m`** on the strip. -/
theorem EdgeData.strip_im_ge (H : EdgeData B A τ₀ τ e he) (hε : 0 < ε) (hετ : ε ≤ τ)
    (hτ' : τ' ≤ edgeTau τ₀ τ) (hz : z ∈ EdgeStripPt ε τ τ' e) :
    stripClo ε τ₀ τ * z.im ≤ (mdet B A z).im := by
  have hz0 := hz.2.2.1
  rcases EdgeStripPt.cases H.tau_pos H.tau_le hz with h | h
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hz0.le).trans (H.im_ge hτ' h)
  · refine le_trans ?_ (H.high hε h (EdgeStripPt.norm_le hε hετ hz)).2.1
    have h1 : ε * z.im ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hz.2.2.2 hε.le
      rwa [mul_inv_cancel₀ hε.ne'] at this
    have h2 := (imhLow_pos one_pos hε H.tau0_pos).le
    calc _ ≤ imhLow 1 ε τ₀ * ε * z.im := mul_le_mul_of_nonneg_right (min_le_right _ _) hz0.le
      _ = imhLow 1 ε τ₀ * (ε * z.im) := by ring
      _ ≤ _ := mul_le_of_le_one_right h2 h1

/-- **`Im m ≤ C √(κ + η)`** on the strip. -/
theorem EdgeData.strip_im_le (H : EdgeData B A τ₀ τ e he) (hε : 0 < ε) (hετ : ε ≤ τ)
    (hτ' : τ' ≤ edgeTau τ₀ τ) (hz : z ∈ EdgeStripPt ε τ τ' e) :
    (mdet B A z).im ≤ stripCup τ₀ τ * √(|z.re - e| + z.im) := by
  rcases EdgeStripPt.cases H.tau_pos H.tau_le hz with h | h
  · exact (H.im_le hτ' h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  · have h1 := (H.high hε h (EdgeStripPt.norm_le hε hετ hz)).2.2.1
    have h2 : 1 ≤ √(|z.re - e| + z.im) :=
      Real.one_le_sqrt.mpr (by linarith [abs_nonneg (z.re - e)])
    have h3 : 0 < τ₀⁻¹ := inv_pos.mpr H.tau0_pos
    calc _ ≤ τ₀⁻¹ := (Complex.im_le_norm _).trans h1
      _ ≤ τ₀⁻¹ * √(|z.re - e| + z.im) := le_mul_of_one_le_right h3.le h2
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)

/-- **`|D| ≥ c`** on the strip, where `κ ≥ τ_*/32` or `η ≥ τ_*/32`. -/
theorem EdgeData.strip_D (H : EdgeData B A τ₀ τ e he) (hε : 0 < ε) (hετ : ε ≤ τ)
    (hτ' : τ' ≤ edgeTau τ₀ τ) (hz : z ∈ EdgeStripPt ε τ τ' e)
    (hf : edgeTau τ₀ τ / 32 ≤ |z.re - e| ∨ edgeTau τ₀ τ / 32 ≤ z.im) :
    stripCD ε τ₀ τ ≤
      ‖1 - Sfac1 B A z (mdet B A z) (mdet B A z) * Sfac2 A (mdet B A z) (mdet B A z)‖ := by
  rcases EdgeStripPt.cases H.tau_pos H.tau_le hz with h | h
  · exact (min_le_left _ _).trans (H.D_far hτ' h hf)
  · exact (min_le_right _ _).trans (H.high hε h (EdgeStripPt.norm_le hε hετ hz)).2.2.2

end AnisotropicLocalLaws
