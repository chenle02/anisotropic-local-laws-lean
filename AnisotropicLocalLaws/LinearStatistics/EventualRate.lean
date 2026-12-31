import AnisotropicLocalLaws.Eigenvalues.EventualRigidity

/-! # Linear-statistics rates under eventual regularity

`eventual_lss_good_whp` gives simultaneous spectral confinement and averaged error bounds.
`eventual_lss_rate_of_laws` turns these into uniform bounds over smooth test functions.
`eventual_linear_statistics_rate` obtains the rates from eventual support data
and edge and bulk regularity, with one high probability event for the whole class.
-/

open MeasureTheory Filter Set Metric
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u v

namespace AnisotropicLocalLaws

variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {atoms : ℕ → Finset ℝ} {ι : ℕ → Type v} {l u : ∀ n, ι n → ℝ} {N : ℕ}
  {χ : ℕ → ℝ} {τ₀ C4 cχ τ τA δ K : ℝ} {c : ℝ → ℝ}

/-- Eventual regularity, the averaged local law, and eigenvalue confinement imply
that the simultaneous linear-statistics event has high probability. -/
theorem eventual_lss_good_whp (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hN : 1 ≤ N)
    (hM : ∀ n, N ≤ n → RegularModel (B n) (A n) τ₀ τ (atoms n) (l n) (u n))
    (hδ : 0 < δ)
    (hlaw : SDom μ (U := fun n => ({z | 0 < z.im ∧ |z.re| ≤ τ⁻¹ ∧ (n : ℝ) ^ (-1 + τ) ≤ z.im ∧
        z.im ≤ τ⁻¹ ∧ ∀ a ∈ (atoms n : Set ℝ), τA ≤ |z.re - a|} : Set ℂ))
      (fun n z ω => ‖mn (B n) (A n) z (Z n ω) - mdet (B n) (A n) z‖)
      (fun n z _ => ((n : ℝ) * (z : ℂ).im)⁻¹))
    (hii : ∀ ε : ℝ, 0 < ε → WHP μ fun n =>
      {ω | ∀ x ∈ spectrum ℝ ((Z n ω)ᵀ * A n * Z n ω + B n),
        infDist x (detLaw (B n) (A n)).support < (n : ℝ) ^ (-(2 / 3 : ℝ) + ε)})
    {ε : ℝ} (hε : 0 < ε) :
    WHP μ fun n => {ω | LssGood (B n) (A n) (atoms n) τ τA δ ε (Z n ω)} := by
  have hB := H.symm_B
  have hA := H.symm_A
  have hp := H.aspect
  have hlip := mdet_lip_of_rep (B := B) (A := A) (Eventually.of_forall hp)
    (fun n => detLaw (B n) (A n)) (by
      filter_upwards [eventually_ge_atTop N] with n hn
      have : Nonempty (Fin (p n)) := ⟨⟨0, (hM n hn).pos.1⟩⟩
      have : Nonempty (Fin n) := ⟨⟨0, hN.trans hn⟩⟩
      exact mdet_rep (hB n) (hA n))
  have h1 := mn_all_atoms hB hA (Eventually.of_forall hp) hlip (hM N le_rfl).tau_pos
    (fun n => (atoms n : Set ℝ)) hlaw hε
  refine ((hii (1 / 3) (by norm_num)).inter h1).mono_eventually ?_
  filter_upwards [eventually_ge_atTop N,
    eventually_le_rpow (2 / δ) (by norm_num : (0 : ℝ) < 1 / 3)] with n hn hnδ
  rintro ω ⟨w1, w2⟩
  have : Nonempty (Fin (p n)) := ⟨⟨0, (hM n hn).pos.1⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, hN.trans hn⟩⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hN.trans hn
  have hH := physH_hermitian (hB n) (hA n) (Z n ω)
  refine ⟨fun j => ?_, w2⟩
  rw [lssEig_eq hH, mem_thickening_iff_infDist_lt
    (Measure.nonempty_support (IsProbabilityMeasure.ne_zero _))]
  have h2 := w1 (hH.eigenvalues j)
    (by rw [add_comm]; exact (mem_spectrum_iff_eig hH _).mpr ⟨j, rfl⟩)
  refine h2.trans_le ?_
  rw [show (-(2 / 3 : ℝ) + 1 / 3) = -(1 / 3) by norm_num, Real.rpow_neg hn0.le]
  refine (inv_anti₀ (by positivity) hnδ).trans (le_of_eq ?_)
  rw [inv_div]

/-- Under eventual regularity and the stated support and scale bounds, an averaged
local law and eigenvalue confinement give one high probability event controlling
spectral confinement and every test function in the class. -/
theorem eventual_lss_rate_of_laws (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hN : 1 ≤ N)
    (hM : ∀ n, N ≤ n → RegularModel (B n) (A n) τ₀ τ (atoms n) (l n) (u n))
    (hbulk : ∀ n, N ≤ n → ∀ k, RegBulk (B n) (A n) (l n k) (u n k) τ c)
    (hpos : ∀ n, N ≤ n → ∀ γ ∈ atoms n, detLaw (B n) (A n) {γ} ≠ 0)
    (hτC : lssC0 τ₀ + 1 ≤ τ⁻¹) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hτA : 0 < τA)
    (hτA1 : τA ≤ min δ (edgeTau τ₀ τ) / 3)
    (hlaw : SDom μ (U := fun n => ({z | 0 < z.im ∧ |z.re| ≤ τ⁻¹ ∧ (n : ℝ) ^ (-1 + τ) ≤ z.im ∧
        z.im ≤ τ⁻¹ ∧ ∀ a ∈ (atoms n : Set ℝ), τA ≤ |z.re - a|} : Set ℂ))
      (fun n z ω => ‖mn (B n) (A n) z (Z n ω) - mdet (B n) (A n) z‖)
      (fun n z _ => ((n : ℝ) * (z : ℂ).im)⁻¹))
    (hii : ∀ ε : ℝ, 0 < ε → WHP μ fun n =>
      {ω | ∀ x ∈ spectrum ℝ ((Z n ω)ᵀ * A n * Z n ω + B n),
        infDist x (detLaw (B n) (A n)).support < (n : ℝ) ^ (-(2 / 3 : ℝ) + ε)}) :
    ∀ ε : ℝ, 0 < ε → WHP μ fun n => {ω |
      (∀ j, lssEig (B n + (Z n ω)ᵀ * A n * Z n ω) j ∈
        thickening δ (detLaw (B n) (A n)).support) ∧
      ∀ f : ℝ → ℝ, LssClass (detLaw (B n) (A n)).support δ K f →
        |∑ j, f (lssEig (B n + (Z n ω)ᵀ * A n * Z n ω) j) -
          p n * ∫ x, f x ∂(detLaw (B n) (A n))| ≤ (n : ℝ) ^ ε ∧
        |∫ x, f x ∂(EmpiricalMeasure.empiricalMeasure
            (lssEig (B n + (Z n ω)ᵀ * A n * Z n ω))) -
          ∫ x, f x ∂(detLaw (B n) (A n))| ≤ (n : ℝ) ^ ε / n} := by
  intro ε hε
  have H1 := hM N le_rfl
  refine (eventual_lss_good_whp H hN hM hδ hlaw hii (by linarith : 0 < ε / 3)).mono_eventually ?_
  filter_upwards [eventually_ge_atTop N,
    eventually_le_rpow (τ₀⁻¹ * (lssC2 τ₀ τ τA c δ (ε / 3) * K)) (by linarith : 0 < ε / 3)]
    with n hn hnK
  intro ω hω
  have Hn := hM n hn
  have : Nonempty (Fin (p n)) := ⟨⟨0, Hn.pos.1⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, hN.trans hn⟩⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hN.trans hn
  have hpn : (0 : ℝ) < p n := by exact_mod_cast Hn.pos.1
  refine ⟨fun j => thickening_mono (by linarith) _ (hω.spec j), fun f hf => ?_⟩
  have h1 := lss_step_all Hn (hbulk n hn) hτC (hpos n hn) hδ hδ1 hτA hτA1 (by linarith) hω hf
  set Δ := lssDiff (B n) (A n) (Z n ω) f with hΔ
  have hTi : 1 ≤ τ₀⁻¹ := (one_le_inv₀ H1.tau0_pos).mpr H1.tau0_le
  have h2 : τ₀⁻¹ * |Δ| ≤ (n : ℝ) ^ ε := by
    refine (mul_le_mul_of_nonneg_left h1 (by linarith)).trans ?_
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right hnK (by positivity)).trans (le_of_eq ?_)
    rw [← Real.rpow_add hn0]
    congr 1
    ring
  refine ⟨(le_mul_of_one_le_left (abs_nonneg _) hTi).trans h2, ?_⟩
  have e : ∫ x, f x ∂(EmpiricalMeasure.empiricalMeasure
      (lssEig (B n + (Z n ω)ᵀ * A n * Z n ω))) - ∫ x, f x ∂(detLaw (B n) (A n)) =
        (p n : ℝ)⁻¹ * Δ := by
    rw [integral_empiricalMeasure_real, Fintype.card_fin, hΔ, lssDiff, mul_sub,
      inv_mul_cancel_left₀ hpn.ne']
  rw [e, abs_mul, abs_of_pos (inv_pos.mpr hpn), le_div_iff₀ hn0]
  have h3 : (n : ℝ) ≤ τ₀⁻¹ * p n := by
    have := (le_div_iff₀ hn0).mp Hn.aspect_low
    rw [inv_mul_eq_div, le_div_iff₀ H1.tau0_pos]
    linarith
  calc (p n : ℝ)⁻¹ * |Δ| * n ≤ (p n : ℝ)⁻¹ * |Δ| * (τ₀⁻¹ * p n) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = τ₀⁻¹ * |Δ| := by field_simp
    _ ≤ _ := h2

/-- Eventual support data and edge and bulk regularity give one high probability
event with spectral confinement and centered linear-statistics error at most nᵋ,
with empirical integral error at most nᵋ/n, for every function in the stated class. -/
theorem eventual_linear_statistics_rate (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hτ : 0 < τ) (hN : 1 ≤ N)
    (hS : ∀ n, N ≤ n → SuppInput (H.symm_A n) (B n) (atoms n) (l n) (u n))
    (hR : ∀ n, N ≤ n → ∀ e : Bool × ι n,
      ∃ he, IsRegularEdge (B n) (A n) τ (endPt (l n) (u n) e) he)
    (hb : ∀ n, N ≤ n → ∀ k, RegBulk (B n) (A n) (l n k) (u n k) τ c) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∀ ε : ℝ, 0 < ε → WHP μ fun n => {ω |
      (∀ j, lssEig (B n + (Z n ω)ᵀ * A n * Z n ω) j ∈
        Metric.thickening δ (detLaw (B n) (A n)).support) ∧
      ∀ f : ℝ → ℝ, LssClass (detLaw (B n) (A n)).support δ K f →
        |∑ j, f (lssEig (B n + (Z n ω)ᵀ * A n * Z n ω) j) -
          p n * ∫ x, f x ∂(detLaw (B n) (A n))| ≤ (n : ℝ) ^ ε ∧
        |∫ x, f x ∂(EmpiricalMeasure.empiricalMeasure
            (lssEig (B n + (Z n ω)ᵀ * A n * Z n ω))) -
          ∫ x, f x ∂(detLaw (B n) (A n))| ≤ (n : ℝ) ^ ε / n} := by
  have hs := smallTau_pos H.tau_pos hτ
  have hsτ : smallTau τ₀ τ ≤ τ := min_le_left _ _
  obtain ⟨s1, -, s3⟩ := smallTau_spec H.tau_pos H.tau_lt.le hs (min_le_right _ _)
  have hM : ∀ n, N ≤ n →
      RegularModel (B n) (A n) τ₀ (smallTau τ₀ τ) (atoms n) (l n) (u n) := fun n hn =>
    H.regularModel hs (by linarith) (hN.trans hn) (hS n hn).supp.supp_eq fun e => by
      obtain ⟨he, h⟩ := hR n hn e
      exact ⟨he, h.mono_tau hsτ⟩
  have hb' := fun n hn k => (hb n hn k).mono_tau hsτ
  have hA : 0 < min δ (edgeTau τ₀ (smallTau τ₀ τ)) / 3 :=
    div_pos (lt_min hδ (edgeTau_pos H.tau_pos hs)) (by norm_num)
  refine eventual_lss_rate_of_laws H hN hM hb' (fun n hn g hg h => ?_) s3 hδ hδ1 hA le_rfl ?_
    (eventual_near_support H hτ hN hS hR)
  · have h1 := (hS n hn).supp.atom_pos g hg
    rw [measureReal_def, h, ENNReal.toReal_zero] at h1
    exact lt_irrefl _ h1
  · have h := (local_law_full_spectrum H hs (by linarith) hA hN hM hb').2
    intro ε hε D hD
    filter_upwards [h ε hε D hD, eventually_ge_atTop N] with n h1 hn w
    exact h1 ⟨w.1, hn, w.2⟩

end AnisotropicLocalLaws
