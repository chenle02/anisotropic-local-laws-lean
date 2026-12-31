import AnisotropicLocalLaws.Ridge.Setup
import AnisotropicLocalLaws.SampleNorm.LocalLawBound

/-! # Stochastic approximation of the ridge inverse

`RidgeSetup.of_model` constructs deterministic ridge hypotheses from the standing assumptions,
positivity and a support gap.
`ridge_regularized` gives scalar equations, analytic extensions, invertibility with high
probability, and anisotropic and trace estimates for the regularized inverse.
-/

open MeasureTheory Filter Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators MatrixOrder

universe u

namespace AnisotropicLocalLaws

variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {p : ℕ → ℕ} {Sg V : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χ : ℕ → ℝ} {τ₀ C4 cχ τ : ℝ}

/-- The standing assumptions, positive definite covariance and penalty, ridge positivity
and a support gap give RidgeSetup for the positive square root of the covariance. -/
theorem RidgeSetup.of_model
    (H : ModelSeq μ p (fun n => ridgeB (CFC.sqrt (Sg n)) (V n)) A Z χ τ₀ C4 cχ)
    (hS : ∀ n, (Sg n).PosDef) (hV : ∀ n, (V n).PosDef) (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 2)
    (hSi : ∀ n, ‖cx (Sg n)⁻¹‖ ≤ τ₀⁻¹)
    (hpos : ∀ n : ℕ, 1 ≤ n → 2 * τ ≤ lamMin (V n) * ‖cx (Sg n)‖⁻¹ -
      ‖cx (A n)⁻‖ * (1 + √((p n : ℝ) / n)) ^ 2)
    (hgap : ∀ n : ℕ, 1 ≤ n →
      τ ≤ Metric.infDist 0 (detLaw (ridgeB (CFC.sqrt (Sg n)) (V n)) (A n)).support) :
    RidgeSetup p Sg (fun n => CFC.sqrt (Sg n)) V A τ τ₀ where
  tau_pos := hτ
  tau_le := hτ1
  tau0_pos := H.tau_pos
  tau0_le := H.tau_lt.le
  root n := isRoot_sqrt (hS n)
  symm_V n := (hV n).1
  symm_A := H.symm_A
  norm_A := H.norm_A
  norm_B := H.norm_B
  norm_Sinv := hSi
  ratio_low := H.aspect_low
  ratio_high := H.aspect
  pos := hpos
  gap := hgap

/-- For `0 < τ ≤ 1/2`, the standing assumptions, ridge positivity and a support gap give
analytic extensions and scalar equations at zero. The regularized inverse exists with high
probability and has norm at most `(τ₀τ)⁻¹`. Its anisotropic and normalized weighted trace errors
are dominated by `χ + n^{-1/2}`; the covariance-weighted trace error is dominated by `n⁻¹`. -/
theorem ridge_regularized [∀ n, IsProbabilityMeasure (μ n)]
    (H : ModelSeq μ p (fun n => ridgeB (CFC.sqrt (Sg n)) (V n)) A Z χ τ₀ C4 cχ)
    (hS : ∀ n, (Sg n).PosDef) (hV : ∀ n, (V n).PosDef) (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 2)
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
      (∀ z : ℂ, ‖z‖ < τ / 2 → DifferentiableAt ℂ (mExt Bv (A n)) z ∧
        DifferentiableAt ℂ (qExt Bv (A n)) z) ∧
      mExt Bv (A n) 0 = (m₀ : ℂ) ∧ qExt Bv (A n) 0 = (q₀ : ℂ) ∧
      IsUnit (1 + m₀ • A n) ∧ IsUnit (V n + q₀ • Sg n) ∧
      m₀ = (n : ℝ)⁻¹ * Matrix.trace (Sg n * (V n + q₀ • Sg n)⁻¹) ∧
      q₀ = (n : ℝ)⁻¹ * Matrix.trace (A n * (1 + m₀ • A n)⁻¹) ∧
      cx (ridgeQbar (Sg n) (V n) q₀) =
        cx (CFC.sqrt (Sg n))⁻¹ * MExt Bv (A n) 0 * cx (CFC.sqrt (Sg n))⁻¹ ∧
      ‖cx (ridgeQbar (Sg n) (V n) q₀)‖ ≤ τ₀⁻¹ * Kext τ τ₀ (τ / 2)) ∧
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
  have h := RidgeSetup.of_model H hS hV hτ hτ1 hSi hpos hgap
  have hχ := H.c4.χ_nonneg
  have hΩ := ridge_event H hτ
  obtain ⟨hJ, hav⟩ := exterior_local_laws (τA := τ / 4) (τ' := τ / 4)
    (Atoms := fun n => {x | detLaw (ridgeB (CFC.sqrt (Sg n)) (V n)) (A n) {x} ≠ 0}) H hτ
    (by linarith) (by linarith) (by linarith)
  have hAt : ∀ n, {x | detLaw (ridgeB (CFC.sqrt (Sg n)) (V n)) (A n) {x} ≠ 0} ⊆
      (detLaw (ridgeB (CFC.sqrt (Sg n)) (V n)) (A n)).support := fun n => atoms_subset_support _
  have hζ : ∀ n, 0 ≤ χ n + (n : ℝ) ^ (-(1 / 2 : ℝ)) := fun n => by
    have := hχ n; positivity
  have han := ridge_aniso_of_reduced h.root h.norm_Sinv hζ
    (h.reduced_aniso le_rfl le_rfl hAt hχ hΩ (by
      intro ε hε D hD
      filter_upwards [hJ ε hε D hD, eventually_ge_atTop 1] with n h1 hn w
      exact h1 ⟨⟨w.1.1, hn, w.1.2⟩, w.2⟩))
  refine ⟨fun n hn => ?_, h.isUnit_whp hΩ, han,
    trace_of_ODomMat hζ (Eventually.of_forall h.ratio_high) han, ?_⟩
  · intro Bv m₀ q₀
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have : Nonempty (Fin (p n)) := ⟨⟨0, h.p_pos hn⟩⟩
    refine ⟨fun z hz => ?_, fun z hz => ?_, mExt_zero, qExt_zero, h.equations hn⟩
    · have e := mExt_eq_mdet (H.symm_B n) (H.symm_A n) hz
      exact ⟨e, by rw [qExt, e]⟩
    · have hd := mExt_differentiableAt (hgap n hn) (hz.trans_le (by linarith))
      exact ⟨hd, qExt_differentiableAt hd (ext_disk (H.symm_B n) (H.symm_A n) hτ (by linarith)
        H.tau_pos H.tau_lt.le (H.norm_A n) (H.norm_B n) (h.ratio hn).1 (h.ratio hn).2 (hgap n hn)
        hz).1⟩
  · refine ridge_trace_Sigma_of_reduced h.root h.tau0_pos (fun n hn => ?_) (fun n => by positivity)
      (h.reduced_trace le_rfl le_rfl hAt hΩ (by
        intro ε hε D hD
        filter_upwards [hav ε hε D hD, eventually_ge_atTop 1] with n h1 hn w
        exact h1 ⟨w.1, hn, w.2⟩))
    have := (h.ratio hn).1
    rwa [Fintype.card_fin, Fintype.card_fin] at this

end AnisotropicLocalLaws
