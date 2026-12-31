import AnisotropicLocalLaws.LinearStatistics.GapCutoff
import AnisotropicLocalLaws.LinearStatistics.GapHelfferSjostrand

/-! # Deterministic eigenvalue counts from resolvent estimates

`GapCountGood` combines spectral confinement with high-strip and exterior averaged bounds.
`gapCountCm` and `gapCountC` specify constants for the resulting count estimate.
`gapCount_step` bounds the centered upper count on this event for every separated cut.
-/

open MeasureTheory Filter Set Metric Topology
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

/-- Spectral confinement and simultaneous averaged error bounds on a high strip
and an exterior domain for one matrix, independent of the choice of real cut. -/
structure GapCountGood {p n : ℕ} (B : Matrix (Fin p) (Fin p) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (τ δ ε : ℝ)
    (Z : Matrix (Fin n) (Fin p) ℝ) : Prop where
  spec : ∀ j, lssEig (B + Zᵀ * A * Z) j ∈ thickening (δ / 2) (detLaw B A).support
  high : ∀ z : ℂ, |z.re| ≤ τ⁻¹ → 1 ≤ z.im → z.im ≤ 2 →
    ‖mn B A z Z - mdet B A z‖ ≤ (n : ℝ) ^ ε * ((n : ℝ) * z.im)⁻¹
  exterior : ∀ z : ℂ, 0 < z.im → |z.re| ≤ τ⁻¹ →
    (n : ℝ) ^ (-1 + τ) ≤ z.im → z.im ≤ 2 →
    δ / 2 ≤ infDist z.re (detLaw B A).support →
    ‖mn B A z Z - mdet B A z‖ ≤ (n : ℝ) ^ ε * ((n : ℝ) * z.im)⁻¹

noncomputable def gapCountCm (τ₀ δ : ℝ) : ℝ := τ₀⁻¹ / (δ / 2) ^ 2

noncomputable def gapCountC (τ₀ τ δ ε : ℝ) : ℝ :=
  10 * τ⁻¹ * lssD (δ / 4) * (4 + ε⁻¹ + 2 * gapCountCm τ₀ δ)

/-- On the simultaneous confinement and resolvent event, the centered count above
any cut separated from the support by δ is at most `gapCountC * n^(2ε)`
under the stated model and scale bounds. -/
theorem gapCount_step {n : ℕ} {M : RowModel.{u} n} {τ₀ C4 cχ τ δ ε : ℝ}
    {r : ℝ → ℝ → ℕ} (H : ModelAt M τ₀ C4 cχ r)
    (h0 : 0 < τ₀) (h01 : τ₀ ≤ 1) (hn : 1 ≤ n)
    (hτ : 0 < τ) (hτ2 : τ ≤ 1 / 2) (hτC : lssC0 τ₀ + 1 ≤ τ⁻¹)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) {ω : M.Ω}
    (hZ : GapCountGood M.B M.A τ δ ε (M.Z ω)) {E : ℝ}
    (hE : δ ≤ infDist E (detLaw M.B M.A).support) :
    |lssDiff M.B M.A (M.Z ω) (gapAbove E)| ≤ gapCountC τ₀ τ δ ε * (n : ℝ) ^ (2 * ε) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hp0 : 0 < M.p := by
    have : (0 : ℝ) < M.p := (mul_pos h0 hn0).trans_le H.aspect_low
    exact_mod_cast this
  have : Nonempty (Fin M.p) := ⟨⟨0, hp0⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hH := physH_hermitian H.symm_B H.symm_A (M.Z ω)
  have hτi : 0 < τ⁻¹ := inv_pos.mpr hτ
  have hD1 : 1 ≤ lssD (δ / 4) := one_le_lssD (by linarith) (by linarith)
  have hNI : thickening δ (detLaw M.B M.A).support ⊆ Icc (-τ⁻¹) τ⁻¹ := by
    intro x hx
    obtain ⟨y, hy, hd⟩ := mem_thickening_iff.mp hx
    have hyb := lss_support_bound H.symm_B H.symm_A h0 h01 H.norm_A H.norm_B
      (by simpa [div_le_iff₀ hn0] using H.aspect) hy
    rw [Real.dist_eq] at hd
    have h1 := abs_le.mp hyb
    have h2 := abs_lt.mp hd
    exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
  obtain ⟨g, hg, hgs, hgf, hgb, hgd⟩ := gapCount_exists_cutoff hδ hδ1 hNI hE
  have s1 : tsupport (deriv g) ⊆ Icc (-τ⁻¹) τ⁻¹ := tsupport_deriv_subset.trans hgs
  have s2 : tsupport (deriv (deriv g)) ⊆ Icc (-τ⁻¹) τ⁻¹ := tsupport_deriv_subset.trans s1
  let T : Set ℝ := Icc (-τ⁻¹) τ⁻¹ \ thickening (δ / 2) (detLaw M.B M.A).support
  have zT1 : ∀ x, x ∉ T → deriv g x = 0 := by
    intro x hx
    by_cases hxI : x ∈ Icc (-τ⁻¹) τ⁻¹
    · exact (hgd x (by by_contra hc; exact hx ⟨hxI, hc⟩)).1
    · exact image_eq_zero_of_notMem_tsupport fun h => hxI (s1 h)
  have zT2 : ∀ x, x ∉ T → deriv (deriv g) x = 0 := by
    intro x hx
    by_cases hxI : x ∈ Icc (-τ⁻¹) τ⁻¹
    · exact (hgd x (by by_contra hc; exact hx ⟨hxI, hc⟩)).2
    · exact image_eq_zero_of_notMem_tsupport fun h => hxI (s2 h)
  have hdist : ∀ x ∈ T, δ / 2 ≤ infDist x (detLaw M.B M.A).support := by
    intro x hx
    exact not_lt.mp fun hc => hx.2 ((mem_thickening_iff_infDist_lt
      (Measure.nonempty_support (IsProbabilityMeasure.ne_zero _))).mpr hc)
  set η₀ : ℝ := (n : ℝ) ^ (-1 + τ) with hη
  have hη0 : 0 < η₀ := Real.rpow_pos_of_pos hn0 _
  have hη1 : η₀ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
  have hC : ∀ x ∈ T, (mdet M.B M.A ⟨x, η₀⟩).im ≤ gapCountCm τ₀ δ := by
    intro x hx
    have key := im_mdet_le (F := detLaw M.B M.A)
      (show IsLimitLaw M.B M.A (detLaw M.B M.A) from
        ⟨inferInstance, mdet_rep H.symm_B H.symm_A⟩)
      (show 0 < δ / 2 by linarith) (ae_dist_of_infDist (hdist x hx)) hη0
    have hy : yr (Fin M.p) (Fin n) ≤ τ₀⁻¹ := by
      simpa [yr, div_le_iff₀ hn0] using H.aspect
    rw [zpt_re_im (⟨x, η₀⟩ : ℂ)] at key
    have hnum : yr (Fin M.p) (Fin n) * η₀ ≤ τ₀⁻¹ := by
      calc
        _ ≤ yr (Fin M.p) (Fin n) * 1 :=
          mul_le_mul_of_nonneg_left hη1 (yr_nonneg (Fin M.p) (Fin n))
        _ = yr (Fin M.p) (Fin n) := mul_one _
        _ ≤ τ₀⁻¹ := hy
    exact key.trans (div_le_div_of_nonneg_right
      hnum (sq_nonneg _))
  have key := gapCount_hs_rate_model_split H.symm_B H.symm_A (M.Z ω) hH
    (S := Icc (-τ⁻¹) τ⁻¹) (T := T) (L := τ⁻¹) (K := 5 * lssD (δ / 4))
    (η₀ := η₀) (a := (n : ℝ) ^ ε / n) (C := gapCountCm τ₀ δ)
    hg hgs Subset.rfl hτi.le (fun x => (hgb x).1) (fun x => (hgb x).2.1)
    (fun x => (hgb x).2.2) hη0 hη1 (by positivity)
    (by unfold gapCountCm; positivity) zT1 zT2
    (fun x hx η hη' => by
      refine (hZ.high ⟨x, η⟩ (abs_le.mpr hx) hη'.1 hη'.2).trans (le_of_eq ?_)
      change (n : ℝ) ^ ε * ((n : ℝ) * η)⁻¹ = _
      rw [mul_inv, div_div, div_eq_mul_inv, mul_inv])
    (fun x hx η hη' => by
      refine (hZ.exterior ⟨x, η⟩ (hη0.trans_le hη'.1) (abs_le.mpr hx.1)
        hη'.1 hη'.2 (hdist x hx)).trans (le_of_eq ?_)
      change (n : ℝ) ^ ε * ((n : ℝ) * η)⁻¹ = _
      rw [mul_inv, div_div, div_eq_mul_inv, mul_inv]) hC
  rw [Fintype.card_fin, Fintype.card_fin] at key
  have heq : lssDiff M.B M.A (M.Z ω) (gapAbove E) =
      ∑ j, g (hH.eigenvalues j) - M.p * ∫ x, g x ∂(detLaw M.B M.A) := by
    have hi : ∫ x, gapAbove E x ∂(detLaw M.B M.A) =
        ∫ x, g x ∂(detLaw M.B M.A) := by
      apply integral_congr_ae
      filter_upwards [Measure.support_mem_ae (μ := detLaw M.B M.A)] with x hx
      exact (hgf x (self_subset_thickening (by linarith) _ hx)).symm
    rw [lssDiff, hi, lssEig_eq hH]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    exact (hgf _ (by simpa only [lssEig_eq hH] using hZ.spec j)).symm
  set X := (n : ℝ) ^ ε with hX
  have hX1 : 1 ≤ X := Real.one_le_rpow hn1 hε.le
  have hX2 : (n : ℝ) ^ (2 * ε) = X * X := by rw [two_mul, Real.rpow_add hn0]
  have hlog : Real.log (1 / η₀) ≤ ε⁻¹ * X := by
    rw [one_div, Real.log_inv, hη, Real.log_rpow hn0]
    have h1 := Real.log_le_rpow_div hn0.le hε
    have h2 := Real.log_nonneg hn1
    have h3 : ε⁻¹ * X = (n : ℝ) ^ ε / ε := by rw [hX, inv_mul_eq_div]
    rw [h3]
    nlinarith
  have hη2 : (n : ℝ) * η₀ ^ 2 ≤ 1 := by
    have e : (n : ℝ) * η₀ ^ 2 = (n : ℝ) ^ (-1 + 2 * τ) := by
      rw [hη, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
      nth_rewrite 1 [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn0]
      congr 1
      push_cast
      ring
    rw [e]
    exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
  have hCm : 0 ≤ gapCountCm τ₀ δ := by unfold gapCountCm; positivity
  have main : (n : ℝ) * (X / n * (4 + Real.log (1 / η₀)) + 2 * gapCountCm τ₀ δ * η₀ ^ 2) ≤
      (4 + ε⁻¹ + 2 * gapCountCm τ₀ δ) * (X * X) := by
    have e : (n : ℝ) * (X / n * (4 + Real.log (1 / η₀)) + 2 * gapCountCm τ₀ δ * η₀ ^ 2) =
        X * (4 + Real.log (1 / η₀)) + 2 * gapCountCm τ₀ δ * (n * η₀ ^ 2) := by field_simp
    rw [e]
    have hεi : 0 < ε⁻¹ := inv_pos.mpr hε
    have h1 : X * (4 + Real.log (1 / η₀)) ≤ X * ((4 + ε⁻¹) * X) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
    have h2 : 2 * gapCountCm τ₀ δ * (n * η₀ ^ 2) ≤ 2 * gapCountCm τ₀ δ * (X * X) :=
      mul_le_mul_of_nonneg_left (hη2.trans (one_le_mul_of_one_le_of_one_le hX1 hX1)) (by linarith)
    linarith
  rw [heq]
  set Δ := |∑ j, g (hH.eigenvalues j) - M.p * ∫ x, g x ∂(detLaw M.B M.A)| with hΔ
  have hπ : Δ ≤ Real.pi * Δ :=
    le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three])
  refine (hπ.trans key).trans ?_
  rw [hX2, gapCountC, mul_assoc _ (n : ℝ)]
  refine (mul_le_mul_of_nonneg_left main (by positivity)).trans (le_of_eq ?_)
  ring

end AnisotropicLocalLaws
