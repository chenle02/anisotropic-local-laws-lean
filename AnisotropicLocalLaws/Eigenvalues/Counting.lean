import AnisotropicLocalLaws.Edge.EdgeMass
import AnisotropicLocalLaws.Probability.NetLipschitz
import AnisotropicLocalLaws.Stieltjes.RectangleCount

/-! # Counting eigenvalues near the greatest edge

`eigCount` counts empirical eigenvalues above an energy and `detCount` is its deterministic
counterpart. `EdgeData.count_on_event` gives a deterministic counting error bound from
an averaged resolvent estimate and spectral confinement.
`counting_whp` gives a simultaneous high probability bound for all energies near the edge.
-/

open MeasureTheory Filter Set Topology
open AnisotropicLocalLaws.StieltjesTransform (stieltjes)
open AnisotropicLocalLaws.EmpiricalMeasure (empiricalMeasure)
open scoped Matrix Matrix.Norms.L2Operator

namespace AnisotropicLocalLaws

/-- `𝔑(E) = #{j : λ_j ≥ E}`. -/
noncomputable def eigCount {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (E : ℝ) : ℕ := (Finset.univ.filter fun j => E ≤ hH.eigenvalues j).card

/-- `𝔑_c(E) = pF([E,∞))`. -/
noncomputable def detCount {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
    (B : Matrix p p ℝ) (A : Matrix n n ℝ) (E : ℝ) : ℝ :=
  Fintype.card p * (detLaw B A).real (Ici E)

theorem eigCount_eq {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (E : ℝ) :
    (eigCount hH E : ℝ) = Fintype.card ι * (empiricalMeasure hH.eigenvalues).real (Ici E) := by
  have h0 : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [measureReal_def, EmpiricalMeasure.empiricalMeasure, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, mul_inv_cancel_left₀ h0,
    ENNReal.toReal_sum fun j _ => measure_ne_top _ _, eigCount, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Measure.dirac_apply' _ measurableSet_Ici, indicator_apply]
  by_cases h : E ≤ hH.eigenvalues j <;> simp [h]

theorem ae_empirical_le {ι : Type*} [Fintype ι] {v : ι → ℝ} {c : ℝ} (h : ∀ j, v j ≤ c) :
    ∀ᵐ t ∂(empiricalMeasure v), t ≤ c := by
  rw [ae_iff]
  have hm : MeasurableSet {t : ℝ | ¬t ≤ c} := (measurableSet_Iic (a := c)).compl
  rw [EmpiricalMeasure.empiricalMeasure, Measure.smul_apply, Measure.finsetSum_apply, Finset.sum_eq_zero, smul_zero]
  intro j _
  rw [Measure.dirac_apply' _ hm]
  exact indicator_of_notMem (fun hj : ¬v j ≤ c => hj (h j)) _

section Matrix
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ} {τ₀ τ e he : ℝ}

/-- An explicit bound of a regular edge. -/
theorem EdgeData.abs_edge_le (H : EdgeData B A τ₀ τ e he) :
    |e| ≤ edgeUp τ + τ₀⁻¹ * (2 * edgeL τ₀ τ) + 4 * τ₀⁻¹ ^ 2 := by
  obtain ⟨_, _⟩ := H.nonempty
  have hT := edgeTau_pos H.tau0_pos H.tau_pos
  have hT1 := (edgeTau_le H.tau0_pos H.tau_pos H.tau_le).trans H.tau_le
  have hup := edgeUp_pos H.tau_pos
  obtain ⟨p1, p2, p3⟩ := edge_point e (edgeTau τ₀ τ)
  set z : ℂ := (e : ℂ) + (edgeTau τ₀ τ : ℂ) * Complex.I with hz
  obtain ⟨-, b2, ⟨-, b3⟩, -⟩ := H.step4 (z := z) (by rw [p2]; exact hT)
    (by have := p3 e hT; rw [sub_self, abs_zero] at this; linarith)
  rw [p1, p2, sub_self, abs_zero, zero_add] at b3
  have hphi : ‖phi A (mdet B A z)‖ ≤ τ₀⁻¹ * (2 * edgeL τ₀ τ) := by
    refine (norm_phi_le _).trans (mul_le_mul ?_ b2 (norm_nonneg _) (by
      have := H.tau0_pos; positivity))
    rw [norm_cx]; exact H.norm_A
  have h1 : √(edgeTau τ₀ τ) ≤ 1 := Real.sqrt_le_one.mpr hT1
  have h2 : |e| ≤ ‖z - phi A (mdet B A z) - he‖ + ‖phi A (mdet B A z)‖ + |he| := by
    have h3 : |e| = |(z).re| := by rw [p1]
    have e1 : z = (z - phi A (mdet B A z) - he) + phi A (mdet B A z) + (he : ℂ) := by ring
    calc |e| = |z.re| := h3
      _ ≤ ‖z‖ := Complex.abs_re_le_norm z
      _ = ‖(z - phi A (mdet B A z) - he) + phi A (mdet B A z) + (he : ℂ)‖ := by rw [← e1]
      _ ≤ _ := by
        refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (le_of_eq ?_))
        rw [Complex.norm_real, Real.norm_eq_abs]
  have h4 := mul_le_mul_of_nonneg_left h1 hup.le
  linarith [H.step1.1]

/-- At a regular greatest support point, an averaged resolvent bound and confinement
of all eigenvalues below `e + τ'/2` give the displayed explicit counting error
for every `E ≥ e - τ'` and `0 < r ≤ ρ ≤ η₀`, with `η₀ < edgeTau τ₀ τ`. -/
theorem EdgeData.count_on_event (H : EdgeData B A τ₀ τ e he)
    (hmax : IsGreatest (detLaw B A).support e) (Z : Matrix n p ℝ)
    (hH : (cx (B + Zᵀ * A * Z)).IsHermitian) {τ' U η₀ r ρ : ℝ} (hτ' : 0 < τ')
    (hτT : τ' ≤ edgeTau τ₀ τ) (hU : 0 ≤ U) (hr : 0 < r) (hrρ : r ≤ ρ) (hρ : ρ ≤ η₀)
    (hη₀ : η₀ < edgeTau τ₀ τ)
    (hlaw : ∀ z : ℂ, e - τ' ≤ z.re ∧ z.re ≤ e + τ' ∧ η₀ ≤ z.im ∧ z.im ≤ 1 →
      ‖mn B A z Z - mdet B A z‖ ≤ U * ((Fintype.card n : ℝ) * z.im)⁻¹)
    (hspec : ∀ j, hH.eigenvalues j ≤ e + τ' / 2) {E : ℝ} (hE : e - τ' ≤ E) :
    Real.pi * |(eigCount hH E : ℝ) - detCount B A E| ≤
      (2 * U + 2 * (cntUp τ₀ τ * √(2 * edgeTau τ₀ τ)) * (Fintype.card n * η₀)) *
        (2 * τ' + 2 * Real.log (1 / r) + Real.pi) +
      2 * (Fintype.card p * (2 * r / τ' + r / ρ)) := by
  obtain ⟨_, _⟩ := H.nonempty
  obtain ⟨hp, hn⟩ := H.card_pos
  have hpi := Real.pi_pos
  have hC := cntUp_pos H.tau0_pos H.tau_pos
  have hT1 := (edgeTau_le H.tau0_pos H.tau_pos H.tau_le).trans H.tau_le
  have hρ0 := hr.trans_le hrρ
  have h0 := hρ0.trans_le hρ
  have hlog : 0 ≤ Real.log (1 / r) := Real.log_nonneg (by
    rw [le_div_iff₀ hr]; linarith)
  set Q := cntUp τ₀ τ * √(2 * edgeTau τ₀ τ) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hFtail := (H.right_side hmax).1
  rcases lt_or_ge (e + τ' / 2) E with hbig | hsmall
  · -- both counts vanish
    have z1 : eigCount hH E = 0 := by
      rw [eigCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _
      exact not_le.mpr ((hspec j).trans_lt hbig)
    have z2 : detCount B A E = 0 := by
      have : (detLaw B A).real (Ici E) = 0 := le_antisymm ((measureReal_mono
        (Ici_subset_Ioi.mpr (by linarith))).trans hFtail.le) measureReal_nonneg
      rw [detCount, this, mul_zero]
    rw [z1, z2, Nat.cast_zero, sub_zero, abs_zero, mul_zero]
    positivity
  have := EmpiricalMeasure.isProbabilityMeasure_empiricalMeasure hH.eigenvalues
  set y : ℝ := (Fintype.card p : ℝ) / Fintype.card n with hy
  have hy0 : 0 < y := by positivity
  have hFs : ∀ᵐ t ∂(detLaw B A), t ≤ e + τ' - τ' / 2 := by
    rw [ae_iff]
    refine measure_mono_null (t := Ioi e) (fun t (ht : ¬t ≤ _) => ?_) ?_
    · exact lt_of_lt_of_le (by linarith) (not_le.mp ht).le
    · exact (measureReal_eq_zero_iff).mp hFtail
  have key := count_det (empiricalMeasure hH.eigenvalues) (detLaw B A) (E := E) (b := e + τ')
    (d := τ' / 2) (r := r) (ρ := ρ) (η₀ := η₀) (U := U / Fintype.card p) (M := Q / y)
    (by linarith) (by positivity) hr hrρ hρ (by linarith) (by positivity) (by positivity)
    (fun x hx η hη => by
      have hη0 : 0 < η := h0.trans_le hη.1
      have hzi : 0 < ((x : ℂ) + (η : ℂ) * Complex.I).im := line_im_pos x hη0
      have h1 := hlaw ((x : ℂ) + (η : ℂ) * Complex.I) (by
        obtain ⟨p1, p2, -⟩ := edge_point x η
        rw [p1, p2]
        exact ⟨hE.trans hx.1, hx.2, hη.1, hη.2⟩)
      rw [mn_eq_stieltjes H.symm_B H.symm_A Z hH _ hzi, mdet_rep H.symm_B H.symm_A _ hzi, ← mul_sub,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg hy0.le, (edge_point x η).2.1] at h1
      rw [← mul_le_mul_iff_right₀ hy0]
      refine h1.trans (le_of_eq ?_)
      rw [hy]; field_simp)
    (fun x hx => by
      have hxe : |x - e| ≤ edgeTau τ₀ τ :=
        abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      rw [H.im_stieltjes_eq x h0]
      refine div_le_div_of_nonneg_right ((H.im_mdet_sqrt hxe h0 hη₀).1.trans ?_) hy0.le
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hC.le)
    (ae_empirical_le fun j => (hspec j).trans (by linarith)) hFs
  have e1 : Real.pi * |(eigCount hH E : ℝ) - detCount B A E| = Fintype.card p * (Real.pi *
      |(empiricalMeasure hH.eigenvalues).real (Ici E) - (detLaw B A).real (Ici E)|) := by
    rw [eigCount_eq, detCount, ← mul_sub, abs_mul, abs_of_pos hp]; ring
  rw [e1]
  refine (mul_le_mul_of_nonneg_left key hp.le).trans ?_
  have e2 : (Fintype.card p : ℝ) * ((2 * (U / Fintype.card p) + 2 * (Q / y) * η₀) *
      (e + τ' - E + 2 * Real.log (1 / r) + Real.pi) + 2 * (r / (τ' / 2) + r / ρ)) =
      (2 * U + 2 * Q * (Fintype.card n * η₀)) *
        (e + τ' - E + 2 * Real.log (1 / r) + Real.pi) +
      2 * (Fintype.card p * (2 * r / τ' + r / ρ)) := by
    rw [hy]; field_simp
  rw [e2]
  refine add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) le_rfl

end Matrix

/-- For positive a and c, `n^{-a} < c` for all sufficiently large n. -/
theorem eventually_rpow_neg_lt {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-a) < c := by
  filter_upwards [eventually_le_rpow (c⁻¹ + 1) ha, eventually_natCast_pos] with n h h0
  rw [Real.rpow_neg h0.le]
  exact inv_lt_of_inv_lt₀ hc (by linarith)

/-- The arithmetic of `counting_whp`: with `r = N⁻²`, `ρ = N⁻¹`, `η₀ = N^{-1+ε}`, `U = N^{δ/2}` the
bound of `count_on_event` is at most `N^δ` once `log N` and a constant are at most `N^{δ/4}`. -/
theorem count_arith {N P k τ' Q δ ε X : ℝ} (h1 : 1 ≤ N) (hP : P ≤ k * N) (hk : 0 ≤ k)
    (hτ' : 0 < τ') (hQ0 : 0 ≤ Q) (hδ : 0 < δ) (hε0 : 0 < ε) (hε1 : ε ≤ δ / 2)
    (hlg : Real.log N ≤ N ^ (δ / 4))
    (hC1 : (2 + 2 * Q) * (2 * τ' + 4 + Real.pi) + 2 * (k * (2 / τ' + 1)) ≤ N ^ (δ / 4))
    (hX : 0 ≤ X)
    (key : Real.pi * X ≤ (2 * N ^ (δ / 2) + 2 * Q * (N * N ^ (-1 + ε))) *
      (2 * τ' + 2 * Real.log (1 / (N ^ 2)⁻¹) + Real.pi) +
      2 * (P * (2 * (N ^ 2)⁻¹ / τ' + (N ^ 2)⁻¹ / N⁻¹))) : X ≤ N ^ δ := by
  have h0 : 0 < N := by linarith
  have hpi := Real.pi_pos
  have r1 : (N ^ 2)⁻¹ ≤ N⁻¹ := inv_anti₀ h0 (by nlinarith)
  have y1 : N * N ^ (-1 + ε) ≤ N ^ (δ / 2) := by
    rw [← Real.rpow_one_add' h0.le (by linarith), show 1 + (-1 + ε) = ε by ring]
    exact Real.rpow_le_rpow_of_exponent_le h1 hε1
  have y2 : Real.log (1 / (N ^ 2)⁻¹) = 2 * Real.log N := by
    rw [one_div, inv_inv, Real.log_pow]; norm_num
  have y3 : (1 : ℝ) ≤ N ^ (δ / 4) := Real.one_le_rpow h1 (by positivity)
  have y4 : (1 : ℝ) ≤ N ^ (δ / 2) := Real.one_le_rpow h1 (by positivity)
  have w3 : P * (2 * (N ^ 2)⁻¹ / τ' + (N ^ 2)⁻¹ / N⁻¹) ≤ k * (2 / τ' + 1) := by
    have a1 : 2 * (N ^ 2)⁻¹ / τ' + (N ^ 2)⁻¹ / N⁻¹ ≤ N⁻¹ * (2 / τ' + 1) := by
      have a2 : (N ^ 2)⁻¹ / N⁻¹ = N⁻¹ := by field_simp
      have a3 : 2 * (N ^ 2)⁻¹ / τ' = (N ^ 2)⁻¹ * (2 / τ') := by ring
      rw [a2, a3, mul_add, mul_one]
      exact add_le_add (mul_le_mul_of_nonneg_right r1 (by positivity)) le_rfl
    calc _ ≤ (k * N) * (N⁻¹ * (2 / τ' + 1)) := mul_le_mul hP a1 (by positivity) (by positivity)
      _ = _ := by field_simp
  have hlog := Real.log_nonneg h1
  have hn34 : N ^ δ = N ^ (δ / 2) * N ^ (δ / 4) * N ^ (δ / 4) := by
    rw [← Real.rpow_add h0, ← Real.rpow_add h0]; ring_nf
  rw [y2] at key
  rw [hn34]
  generalize N ^ (δ / 2) = a at *
  generalize N ^ (δ / 4) = b at *
  generalize N * N ^ (-1 + ε) = c at *
  have w1 : 2 * a + 2 * Q * c ≤ (2 + 2 * Q) * a := by
    linarith [mul_le_mul_of_nonneg_left y1 hQ0]
  have w2 : 2 * τ' + 2 * (2 * Real.log N) + Real.pi ≤ (2 * τ' + 4 + Real.pi) * b := by
    linarith [mul_le_mul_of_nonneg_left y3 (by positivity : 0 ≤ 2 * τ' + Real.pi)]
  have ha : 0 < a := by linarith
  have hb : 0 < b := by linarith
  have w4 : Real.pi * X ≤ a * b * b := by
    calc Real.pi * X ≤ _ := key
      _ ≤ ((2 + 2 * Q) * a) * ((2 * τ' + 4 + Real.pi) * b) + 2 * (k * (2 / τ' + 1)) :=
        add_le_add (mul_le_mul w1 w2 (by positivity) (by positivity))
          (mul_le_mul_of_nonneg_left w3 (by norm_num))
      _ ≤ ((2 + 2 * Q) * a) * ((2 * τ' + 4 + Real.pi) * b) + 2 * (k * (2 / τ' + 1)) * (a * b) :=
        add_le_add le_rfl (le_mul_of_one_le_right (by positivity)
          (one_le_mul_of_one_le_of_one_le y4 y3))
      _ = a * b * ((2 + 2 * Q) * (2 * τ' + 4 + Real.pi) + 2 * (k * (2 / τ' + 1))) := by ring
      _ ≤ a * b * b := mul_le_mul_of_nonneg_left hC1 (by positivity)
  refine le_trans (le_mul_of_one_le_left hX ?_) w4
  linarith [Real.pi_gt_three]

section Prob
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {p : ℕ → ℕ}
  {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ} {A : ∀ n, Matrix (Fin n) (Fin n) ℝ}
  {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ} {e he : ℕ → ℝ} {τ₀ τ τ' ε₀ : ℝ}

/-- An averaged local law near a regular greatest support point and upper spectral
confinement at scale n^{-2/3+ε₀} give, with high probability,
`|eigCount E - detCount E| ≤ n^δ` for all `E ≥ e - τ'` simultaneously. -/
theorem counting_whp (hB : ∀ n, (B n)ᵀ = B n) (hA : ∀ n, (A n)ᵀ = A n)
    (H : ∀ᶠ n : ℕ in atTop, EdgeData (B n) (A n) τ₀ τ (e n) (he n))
    (hmax : ∀ᶠ n : ℕ in atTop, IsGreatest (detLaw (B n) (A n)).support (e n))
    (hτ' : 0 < τ') (hτT : τ' ≤ edgeTau τ₀ τ)
    (hlaw : ∀ ε : ℝ, 0 < ε → ε < τ → SDom μ
      (U := fun n => ({z | e n - τ' ≤ z.re ∧ z.re ≤ e n + τ' ∧ (n : ℝ) ^ (-1 + ε) ≤ z.im ∧
        z.im ≤ 1} : Set ℂ))
      (fun n z ω => ‖mn (B n) (A n) z (Z n ω) - mdet (B n) (A n) z‖)
      (fun n z _ => ((n : ℝ) * (z : ℂ).im)⁻¹))
    (hε₀ : ε₀ < 2 / 3)
    (hii : WHP μ fun n => {ω | ∀ j, (physH_hermitian (hB n) (hA n) (Z n ω)).eigenvalues j <
      e n + (n : ℝ) ^ (-(2 / 3) + ε₀)}) {δ : ℝ} (hδ : 0 < δ) :
    WHP μ fun n => {ω | ∀ E : ℝ, e n - τ' ≤ E →
      |(eigCount (physH_hermitian (hB n) (hA n) (Z n ω)) E : ℝ) - detCount (B n) (A n) E| ≤
        (n : ℝ) ^ δ} := by
  obtain ⟨n₀, H₀⟩ := H.exists
  have hτ0 := H₀.tau0_pos
  have hτ := H₀.tau_pos
  have hτ1 := H₀.tau_le
  have hT := edgeTau_pos hτ0 hτ
  have hC := cntUp_pos hτ0 hτ
  clear H₀
  set ε := min (δ / 2) (τ / 2) with hε
  have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
  have hε1 : ε ≤ δ / 2 := min_le_left _ _
  have hε2 : ε ≤ τ / 2 := min_le_right _ _
  have hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ τ₀⁻¹ * n := by
    filter_upwards [H, eventually_natCast_pos] with n h h0
    have := h.aspect_up
    rwa [Fintype.card_fin, Fintype.card_fin, div_le_iff₀ h0] at this
  have hbd := H.mono fun n h => h.abs_edge_le
  set R := edgeUp τ + τ₀⁻¹ * (2 * edgeL τ₀ τ) + 4 * τ₀⁻¹ ^ 2 with hR
  have hbox := mn_all_box (μ := μ) (Z := Z) (R := R + τ') (h := 1) (δ := δ / 2) hB hA hp
    (mdet_lip_of_rep hp (fun n => detLaw (B n) (A n)) (by
      filter_upwards [H] with n h
      obtain ⟨_, _⟩ := h.nonempty
      exact mdet_rep (hB n) (hA n))) hε0.le
    (hbd.mono fun n h => by linarith [(abs_le.mp h).1])
    (hbd.mono fun n h => by linarith [(abs_le.mp h).2]) (hlaw ε hε0 (by linarith)) (by positivity)
  set Q := cntUp τ₀ τ * √(2 * edgeTau τ₀ τ) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set C₁ := (2 + 2 * Q) * (2 * τ' + 4 + Real.pi) + 2 * (τ₀⁻¹ * (2 / τ' + 1)) with hC₁
  intro D hD
  filter_upwards [hbox.inter hii D hD, H, hmax, hp, eventually_natCast_pos,
    eventually_one_le_natCast, eventually_rpow_neg_lt (a := 1 - ε) (by linarith) hT,
    eventually_rpow_neg_lt (a := 2 / 3 - ε₀) (c := τ' / 2) (by linarith) (by positivity),
    eventually_log_le_rpow (c := δ / 4) (by positivity),
    eventually_le_rpow C₁ (δ := δ / 4) (by positivity)] with n hP h hm hpn h0 h1 hη hκ hlg hC1
  refine (measureReal_mono (compl_subset_compl.mpr ?_)).trans hP
  rintro ω ⟨o1, o2⟩ E hE
  have x1 : (n : ℝ) ^ (-1 + ε) < edgeTau τ₀ τ := by
    rwa [show -1 + ε = -(1 - ε) by ring]
  have x2 : (n : ℝ) ^ (-(2 / 3) + ε₀) < τ' / 2 := by
    rwa [show -(2 / 3) + ε₀ = -(2 / 3 - ε₀) by ring]
  have r1 : ((n : ℝ) ^ 2)⁻¹ ≤ (n : ℝ)⁻¹ := inv_anti₀ h0 (by nlinarith)
  have r2 : (n : ℝ)⁻¹ ≤ (n : ℝ) ^ (-1 + ε) := inv_natCast_le_rpow h1 hε0.le
  have key := h.count_on_event hm (Z n ω) (physH_hermitian (hB n) (hA n) (Z n ω))
    (U := (n : ℝ) ^ (δ / 2)) (η₀ := (n : ℝ) ^ (-1 + ε)) (r := ((n : ℝ) ^ 2)⁻¹) (ρ := (n : ℝ)⁻¹)
    hτ' hτT (by positivity) (by positivity) r1 r2 x1
    (fun z hz => by rw [Fintype.card_fin]; exact o1 z hz)
    (fun j => ((o2 j).trans (by linarith)).le) hE
  rw [Fintype.card_fin, Fintype.card_fin] at key
  exact count_arith h1 hpn (by positivity) hτ' hQ0 hδ hε0 hε1 hlg hC1 (abs_nonneg _) key

end Prob

end AnisotropicLocalLaws
