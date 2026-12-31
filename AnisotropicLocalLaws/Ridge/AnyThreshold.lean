import AnisotropicLocalLaws.Ridge.Regularized

/-! # Ridge estimates for a positive threshold

`ridge_inverse_whp` proves invertibility and an inverse norm bound for every positive τ.
`ridge_regularized_any_tau` gives analytic continuations, scalar equations and stochastic
bounds for the ridge inverse under positivity and separation from the deterministic support.
-/

open MeasureTheory Filter Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators MatrixOrder

universe u

namespace AnisotropicLocalLaws

variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {p : ℕ → ℕ} {Sg V : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χ : ℕ → ℝ} {τ₀ C4 cχ τ : ℝ}

/-- Under the standing assumptions and ridge positivity, the regularized covariance is
invertible with high probability and its inverse has norm at most `(τ₀τ)⁻¹`. -/
theorem ridge_inverse_whp [∀ n, IsProbabilityMeasure (μ n)]
    (H : ModelSeq μ p (fun n => ridgeB (CFC.sqrt (Sg n)) (V n)) A Z χ τ₀ C4 cχ)
    (hS : ∀ n, (Sg n).PosDef) (hV : ∀ n, (V n).PosDef) (hτ : 0 < τ)
    (hSi : ∀ n, ‖cx (Sg n)⁻¹‖ ≤ τ₀⁻¹)
    (hpos : ∀ n : ℕ, 1 ≤ n → 2 * τ ≤ lamMin (V n) * ‖cx (Sg n)‖⁻¹ -
      ‖cx (A n)⁻‖ * (1 + √((p n : ℝ) / n)) ^ 2) :
    WHP μ fun n => {ω | IsUnit (CFC.sqrt (Sg n) * (Z n ω)ᵀ * A n * Z n ω * CFC.sqrt (Sg n) + V n) ∧
      ‖cx (ridgeQ (CFC.sqrt (Sg n)) (V n) (A n) (Z n ω))‖ ≤ (τ₀ * τ)⁻¹} := by
  have hΩ := ridge_event H hτ
  intro D hD
  filter_upwards [hΩ D hD, eventually_ge_atTop 1] with n h1 hn
  refine (measureReal_mono (compl_subset_compl.mpr ?_)).trans h1
  intro ω hω
  have h00 := H.tau_pos
  have hr := isRoot_sqrt (hS n)
  have hV0 : 0 ≤ lamMin (V n) := by
    have g1 := hpos n hn
    have g2 : 0 ≤ ‖cx (A n)⁻‖ * (1 + √((p n : ℝ) / n)) ^ 2 := by positivity
    have g3 : 0 < lamMin (V n) * ‖cx (Sg n)‖⁻¹ := by linarith
    exact (pos_of_mul_pos_left g3 (by positivity)).le
  obtain ⟨h2, h3⟩ := coercive_resolvent
    (ridge_quad hr (hV n).1 hV0 (H.symm_A n) (hpos n hn) hω) (z := 0)
    (by rw [norm_zero]; exact hτ)
  rw [zero_smul, sub_zero] at h2 h3
  rw [norm_zero, sub_zero] at h3
  refine ⟨?_, ?_⟩
  · rw [← ridge_identity hr]
    exact (hr.unit.mul ((isUnit_cx_iff_real _).mp h2)).mul hr.unit
  · rw [ridgeQ_eq hr, cx_mul, cx_mul, ← cx_nonsing_inv (_ + _)]
    calc _ ≤ ‖cx (CFC.sqrt (Sg n))⁻¹‖ *
            ‖(cx (ridgeB (CFC.sqrt (Sg n)) (V n) + (Z n ω)ᵀ * A n * Z n ω))⁻¹‖ *
          ‖cx (CFC.sqrt (Sg n))⁻¹‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ = ‖cx (CFC.sqrt (Sg n))⁻¹‖ ^ 2 *
            ‖(cx (ridgeB (CFC.sqrt (Sg n)) (V n) + (Z n ω)ᵀ * A n * Z n ω))⁻¹‖ := by ring
      _ ≤ τ₀⁻¹ * τ⁻¹ := by
          rw [hr.norm_inv_sq]
          exact mul_le_mul (hSi n) h3 (norm_nonneg _) (by positivity)
      _ = _ := by rw [mul_inv]

/-- For every positive τ, ridge positivity and a support gap give scalar equations at zero,
analytic extensions and three stochastic error bounds for the regularized inverse.
The norm constant uses `min τ (1/2)`; the random inverse bound uses τ itself. -/
theorem ridge_regularized_any_tau [∀ n, IsProbabilityMeasure (μ n)]
    (H : ModelSeq μ p (fun n => ridgeB (CFC.sqrt (Sg n)) (V n)) A Z χ τ₀ C4 cχ)
    (hS : ∀ n, (Sg n).PosDef) (hV : ∀ n, (V n).PosDef) (hτ : 0 < τ)
    (hSi : ∀ n, ‖cx (Sg n)⁻¹‖ ≤ τ₀⁻¹)
    (hpos : ∀ n : ℕ, 1 ≤ n → 2 * τ ≤ lamMin (V n) * ‖cx (Sg n)‖⁻¹ -
      ‖cx (A n)⁻‖ * (1 + √((p n : ℝ) / n)) ^ 2)
    (hgap : ∀ n : ℕ, 1 ≤ n →
      τ ≤ Metric.infDist 0 (detLaw (ridgeB (CFC.sqrt (Sg n)) (V n)) (A n)).support) :
    (∀ n : ℕ, 1 ≤ n →
      let Bv := ridgeB (CFC.sqrt (Sg n)) (V n)
      let m₀ := ridgeM0 Bv (A n)
      let q₀ := ridgeQ0 Bv (A n)
      (∀ z : ℂ, 0 < z.im → mExt Bv (A n) z = mdet Bv (A n) z ∧
        qExt Bv (A n) z = phi (A n) (mdet Bv (A n) z)) ∧
      (∀ z : ℂ, ‖z‖ < τ → DifferentiableAt ℂ (mExt Bv (A n)) z) ∧
      (∀ z : ℂ, ‖z‖ < min τ 1 / 2 → DifferentiableAt ℂ (qExt Bv (A n)) z) ∧
      mExt Bv (A n) 0 = (m₀ : ℂ) ∧ qExt Bv (A n) 0 = (q₀ : ℂ) ∧
      IsUnit (1 + m₀ • A n) ∧ IsUnit (V n + q₀ • Sg n) ∧
      m₀ = (n : ℝ)⁻¹ * Matrix.trace (Sg n * (V n + q₀ • Sg n)⁻¹) ∧
      q₀ = (n : ℝ)⁻¹ * Matrix.trace (A n * (1 + m₀ • A n)⁻¹) ∧
      cx (ridgeQbar (Sg n) (V n) q₀) =
        cx (CFC.sqrt (Sg n))⁻¹ * MExt Bv (A n) 0 * cx (CFC.sqrt (Sg n))⁻¹ ∧
      ‖cx (ridgeQbar (Sg n) (V n) q₀)‖ ≤
        τ₀⁻¹ * Kext (min τ (1 / 2)) τ₀ (min τ (1 / 2) / 2)) ∧
    (WHP μ fun n => {ω | IsUnit (CFC.sqrt (Sg n) * (Z n ω)ᵀ * A n * Z n ω * CFC.sqrt (Sg n) + V n) ∧
      ‖cx (ridgeQ (CFC.sqrt (Sg n)) (V n) (A n) (Z n ω))‖ ≤ (τ₀ * τ)⁻¹}) ∧
    ODomMat μ (U := fun _ => Unit) (I := fun n => Fin (p n)) (fun n _ ω =>
      cx (ridgeQ (CFC.sqrt (Sg n)) (V n) (A n) (Z n ω) -
        ridgeQbar (Sg n) (V n) (ridgeQ0 (ridgeB (CFC.sqrt (Sg n)) (V n)) (A n))))
      (fun n _ _ => χ n + (n : ℝ) ^ (-(1 / 2 : ℝ))) ∧
    SDom μ (U := fun n => {W : Matrix (Fin (p n)) (Fin (p n)) ℝ // ‖cx W‖ ≤ 1})
      (fun n W ω => |(p n : ℝ)⁻¹ * Matrix.trace ((ridgeQ (CFC.sqrt (Sg n)) (V n) (A n) (Z n ω) -
        ridgeQbar (Sg n) (V n) (ridgeQ0 (ridgeB (CFC.sqrt (Sg n)) (V n)) (A n))) * W.1)|)
      (fun n _ _ => χ n + (n : ℝ) ^ (-(1 / 2 : ℝ))) ∧
    SDom μ (U := fun _ => Unit) (fun n _ ω => |(p n : ℝ)⁻¹ * Matrix.trace
      ((ridgeQ (CFC.sqrt (Sg n)) (V n) (A n) (Z n ω) -
        ridgeQbar (Sg n) (V n) (ridgeQ0 (ridgeB (CFC.sqrt (Sg n)) (V n)) (A n))) * Sg n)|)
      (fun n _ _ => (n : ℝ)⁻¹) := by
  have hσ : 0 < min τ (1 / 2) := lt_min hτ (by norm_num)
  have hστ : min τ (1 / 2) ≤ τ := min_le_left _ _
  obtain ⟨h1, -, h3, h4, h5⟩ := ridge_regularized H hS hV hσ (min_le_right _ _) hSi
    (fun n hn => le_trans (by linarith) (hpos n hn)) (fun n hn => hστ.trans (hgap n hn))
  refine ⟨fun n hn => ?_, ridge_inverse_whp H hS hV hτ hSi hpos, h3, h4, h5⟩
  intro Bv m₀ q₀
  obtain ⟨a1, -, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h1 n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpp : 0 < p n := by exact_mod_cast (mul_pos H.tau_pos hn').trans_le (H.aspect_low n)
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Fin (p n)) := ⟨⟨0, hpp⟩⟩
  have hy : τ₀ ≤ (Fintype.card (Fin (p n)) : ℝ) / Fintype.card (Fin n) ∧
      (Fintype.card (Fin (p n)) : ℝ) / Fintype.card (Fin n) ≤ τ₀⁻¹ := by
    rw [Fintype.card_fin, Fintype.card_fin]
    exact ⟨(le_div_iff₀ hn').mpr (H.aspect_low n), (div_le_iff₀ hn').mpr (H.aspect n)⟩
  have h1' : min τ 1 ≤ τ := min_le_left _ _
  have h0' : 0 < min τ 1 := lt_min hτ one_pos
  refine ⟨a1, fun z hz => mExt_differentiableAt (hgap n hn) hz, fun z hz => ?_, a3, a4, a5, a6,
    a7, a8, a9, a10⟩
  have hd : DifferentiableAt ℂ (mExt Bv (A n)) z :=
    mExt_differentiableAt (hgap n hn) (hz.trans_le (by linarith))
  exact qExt_differentiableAt hd (ext_disk (H.symm_B n) (H.symm_A n) h0' (min_le_right _ _)
    H.tau_pos H.tau_lt.le (H.norm_A n) (H.norm_B n) hy.1 hy.2 (h1'.trans (hgap n hn)) hz).1

end AnisotropicLocalLaws
