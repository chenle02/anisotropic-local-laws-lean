import AnisotropicLocalLaws.Ridge.Theorem
import AnisotropicLocalLaws.Ridge.UniformStatements

/-! # Hypotheses for uniform ridge estimates

`RidgeModelAt` collects assumptions at a fixed size with a separate inverse covariance bound.
`ridgeModelFill` is a sign model with penalty twice the identity, and `ridgeModelFill_at`
verifies its assumptions. `ridge_inverse_whp_bound` gives a high probability inverse bound.
-/

open MeasureTheory Filter Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators MatrixOrder

universe u

namespace AnisotropicLocalLaws

/-- The standing assumptions at one size, positive definite covariance and penalty,
a separate inverse covariance bound, and ridge positivity. -/
structure RidgeModelAt {n : ℕ} (M : RidgeRow.{u} n) (δ c C4 cχ : ℝ)
    (r : ℝ → ℝ → ℕ) (τ : ℝ) : Prop where
  modelAtSize : ModelAt M.toRow δ C4 cχ r
  sigma_pos : M.Sg.PosDef
  v_pos : M.V.PosDef
  sigma_inv : ‖cx M.Sg⁻¹‖ ≤ c⁻¹
  positivity : 1 ≤ n → 2 * τ ≤ lamMin M.V * ‖cx M.Sg‖⁻¹ -
    ‖cx M.A⁻‖ * (1 + √((M.p : ℝ) / n)) ^ 2

/-- Independent signs with identity covariance and weight and penalty twice the identity. -/
noncomputable def ridgeModelFill (n : ℕ) : RidgeRow.{u} n :=
  { ridgeFill n with V := (2 : ℝ) • 1 }

/-- The sign model with penalty twice the identity satisfies RidgeModelAt
under the stated parameter bounds and `τ < 1`. -/
theorem ridgeModelFill_at {δ c C4 cχ τ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hc : 0 < c) (hc1 : c ≤ 1) (hC : 1 ≤ C4) (hχ : 0 < cχ) (hχ2 : cχ ≤ 1 / 2)
    (hτ1 : τ < 1) (r : ℝ → ℝ → ℕ) (n : ℕ) :
    RidgeModelAt (ridgeModelFill.{u} n) δ c C4 cχ r τ := by
  have hd1 : δ ≤ 1 := by linarith
  have D := ridgeFill_modelAt.{u} hδ hd1 hC hχ hχ2 r n
  refine ⟨?_, Matrix.PosDef.one, ?_, ridgeFill_norm_inv.{u} hc hc1 n, ?_⟩
  · refine { D with symm_B := ?_, norm_B := ?_ }
    · change (ridgeB (CFC.sqrt (1 : Matrix (Fin n) (Fin n) ℝ)) ((2 : ℝ) • 1))ᵀ =
        ridgeB (CFC.sqrt (1 : Matrix (Fin n) (Fin n) ℝ)) ((2 : ℝ) • 1)
      rw [CFC.sqrt_one, ridgeB, inv_one, one_mul, mul_one,
        Matrix.transpose_smul, Matrix.transpose_one]
    · change ‖cx (ridgeB (CFC.sqrt (1 : Matrix (Fin n) (Fin n) ℝ)) ((2 : ℝ) • 1))‖ ≤ δ⁻¹
      rw [CFC.sqrt_one, ridgeB, inv_one, one_mul, mul_one, norm_cx_smul]
      have hn : ‖cx (1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 := by
        rw [show cx (1 : Matrix (Fin n) (Fin n) ℝ) = 1 from
          Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one]
        exact matrix_identity_norm_le_one
      have hinv : (2 : ℝ) ≤ δ⁻¹ := by
        calc 2 = (1 / 2 : ℝ)⁻¹ := by norm_num
             _ ≤ δ⁻¹ := inv_anti₀ hδ hδ1
      calc |(2 : ℝ)| * ‖cx (1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 2 := by
             rw [abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
             linarith
           _ ≤ δ⁻¹ := hinv
  · change ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef
    rw [Matrix.smul_one_eq_diagonal]
    exact Matrix.PosDef.diagonal fun _ => by norm_num
  · intro hn
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    change 2 * τ ≤ lamMin ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) *
      ‖cx (1 : Matrix (Fin n) (Fin n) ℝ)‖⁻¹ -
      ‖cx ((1 : Matrix (Fin n) (Fin n) ℝ))⁻‖ * (1 + √((n : ℝ) / n)) ^ 2
    have hneg : (1 : Matrix (Fin n) (Fin n) ℝ)⁻ = 0 :=
      (CFC.negPart_eq_zero_iff _).mpr (Matrix.nonneg_iff_posSemidef.mpr Matrix.PosSemidef.one)
    have hl : lamMin ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) = 2 := by
      rw [lamMin, ← Algebra.algebraMap_eq_smul_one, spectrum.scalar_eq, csInf_singleton]
    rw [hneg, show cx (0 : Matrix (Fin n) (Fin n) ℝ) = 0 from
      Matrix.map_zero _ Complex.ofReal_zero, norm_zero, zero_mul, hl,
      show cx (1 : Matrix (Fin n) (Fin n) ℝ) = 1 from
      Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one, norm_one]
    norm_num
    linarith

variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {p : ℕ → ℕ} {Sg V : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χ : ℕ → ℝ} {τ₀ C4 cχ τ : ℝ}

/-- A separate inverse covariance bound gives a high probability inverse norm bound
`‖Q_V‖ ≤ (cτ)⁻¹` under the standing assumptions and ridge positivity. -/
theorem ridge_inverse_whp_bound [∀ n, IsProbabilityMeasure (μ n)]
    (H : ModelSeq μ p (fun n => ridgeB (CFC.sqrt (Sg n)) (V n)) A Z χ τ₀ C4 cχ)
    (hS : ∀ n, (Sg n).PosDef) (hV : ∀ n, (V n).PosDef) (hτ : 0 < τ)
    {c : ℝ} (hc : 0 < c) (hSi : ∀ n, ‖cx (Sg n)⁻¹‖ ≤ c⁻¹)
    (hpos : ∀ n : ℕ, 1 ≤ n → 2 * τ ≤ lamMin (V n) * ‖cx (Sg n)‖⁻¹ -
      ‖cx (A n)⁻‖ * (1 + √((p n : ℝ) / n)) ^ 2) :
    WHP μ fun n => {ω | IsUnit (CFC.sqrt (Sg n) * (Z n ω)ᵀ * A n * Z n ω * CFC.sqrt (Sg n) + V n) ∧
      ‖cx (ridgeQ (CFC.sqrt (Sg n)) (V n) (A n) (Z n ω))‖ ≤ (c * τ)⁻¹} := by
  have hΩ := ridge_event H hτ
  intro D hD
  filter_upwards [hΩ D hD, eventually_ge_atTop 1] with n h1 hn
  refine (measureReal_mono (compl_subset_compl.mpr ?_)).trans h1
  intro ω hω
  have h00 := hc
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
      _ ≤ c⁻¹ * τ⁻¹ := by
          rw [hr.norm_inv_sq]
          exact mul_le_mul (hSi n) h3 (norm_nonneg _) (by positivity)
      _ = _ := by rw [mul_inv]

end AnisotropicLocalLaws
