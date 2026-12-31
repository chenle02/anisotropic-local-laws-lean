import AnisotropicLocalLaws.Component.ExteriorStability
import AnisotropicLocalLaws.Dyson.LimitingMeasure
import AnisotropicLocalLaws.Truncation.MomentConditions
import AnisotropicLocalLaws.Truncation.TransferLaw

/-! # Local laws on the exterior spectral domain

`ModelSeq` states the standing assumptions for a sequence of random matrices.
`ThetaExt` defines the domain away from the deterministic support and specified atoms.
`ModelSeq.ext_modelDet` supplies deterministic bounds there.
`local_law_exterior` gives anisotropic scale χ + Ψ and the averaged bound retaining χ.
-/

open MeasureTheory Filter Finset ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u v

namespace AnisotropicLocalLaws

/-- The standing assumptions for a matrix sequence: symmetry, independent centered
entries with variance 1/n and a fourth moment bound, bounded norms and aspect ratio,
and entry tail control. The positive lower norm bound on A is required at positive sizes. -/
structure ModelSeq {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    (p : ℕ → ℕ) (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ) (A : ∀ n, Matrix (Fin n) (Fin n) ℝ)
    (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ) (χ : ℕ → ℝ) (τ₀ C4 cχ : ℝ) : Prop where
  tau_pos : 0 < τ₀
  tau_lt : τ₀ < 1
  C4_pos : 0 < C4
  symm_B : ∀ n, (B n)ᵀ = B n
  symm_A : ∀ n, (A n)ᵀ = A n
  c1 : ∀ n, IidEntries (μ n) n (p n) (Z n) C4
  norm_A_low : ∀ n, 1 ≤ n → τ₀ ≤ ‖cx (A n)‖
  norm_A : ∀ n, ‖cx (A n)‖ ≤ τ₀⁻¹
  norm_B : ∀ n, ‖cx (B n)‖ ≤ τ₀⁻¹
  aspect_low : ∀ n : ℕ, τ₀ * n ≤ p n
  aspect : ∀ n : ℕ, (p n : ℝ) ≤ τ₀⁻¹ * n
  c4 : EntryTailControl μ p Z χ cχ

/-- The exterior domain for the deterministic law, with a specified excluded atom set. -/
def ThetaExt (p : ℕ → ℕ) (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (A : ∀ n, Matrix (Fin n) (Fin n) ℝ) (τ τA τ' : ℝ) (Atoms : ℕ → Set ℝ) : ℕ → Set ℂ :=
  ThetaOutN τ τA τ' Atoms (fun n => (detLaw (B n) (A n)).support)

theorem ThetaExt.mem_ThetaOut {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
    {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {τ τA τ' : ℝ} {Atoms : ℕ → Set ℝ} {n : ℕ} {z : ℂ}
    (hz : z ∈ ThetaExt p B A τ τA τ' Atoms n) : z ∈ ThetaOut (detLaw (B n) (A n)) τ τ' := by
  refine ⟨hz.1.2.1, ?_, hz.1.1, hz.1.2.2.2.1⟩
  rw [Metric.le_infDist (Measure.nonempty_support (IsProbabilityMeasure.ne_zero _))]
  intro t ht
  rw [Real.dist_eq]
  exact hz.2 t ht

/-- `η ≥ 1/n` on the domain. -/
theorem ThetaExt.eta_ge {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
    {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {τ τA τ' : ℝ} (hτ : 0 < τ) {Atoms : ℕ → Set ℝ} (n : ℕ)
    (u : DomLab 1 (ThetaExt p B A τ τA τ' Atoms) n) : (n : ℝ)⁻¹ ≤ u.1.im := by
  refine le_trans ?_ u.2.2.1.2.2.1
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast u.2.1) (by linarith)

section Main
variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χ : ℕ → ℝ} {τ₀ C4 cχ τ τA τ' : ℝ} {Atoms : ℕ → Set ℝ}

omit [∀ n, IsProbabilityMeasure (μ n)] in
/-- At positive size the two dimensions are nonempty and the aspect ratio lies in `[τ₀, τ₀⁻¹]`. -/
theorem ModelSeq.at_size (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) {n : ℕ} (hn : 1 ≤ n) :
    Nonempty (Fin n) ∧ Nonempty (Fin (p n)) ∧
      τ₀ ≤ (Fintype.card (Fin (p n)) : ℝ) / Fintype.card (Fin n) ∧
      (Fintype.card (Fin (p n)) : ℝ) / Fintype.card (Fin n) ≤ τ₀⁻¹ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := H.aspect_low n
  have hp : 0 < p n := by
    have : (0 : ℝ) < p n := (mul_pos H.tau_pos hn0).trans_le h1
    exact_mod_cast this
  rw [Fintype.card_fin, Fintype.card_fin, le_div_iff₀ hn0, div_le_iff₀ hn0]
  exact ⟨⟨⟨0, hn⟩⟩, ⟨⟨0, hp⟩⟩, h1, H.aspect n⟩

theorem isLimitLaw_detLaw {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
    [Nonempty p] [Nonempty n] {B : Matrix p p ℝ} {A : Matrix n n ℝ} (hB : Bᵀ = B) (hA : Aᵀ = A) :
    IsLimitLaw B A (detLaw B A) :=
  ⟨inferInstance, fun _ hz => mdet_eq_detLaw hB hA hz⟩

omit [∀ n, IsProbabilityMeasure (μ n)] in
/-- Deterministic model bounds hold on the exterior domain with `K = Kext τ τ₀ τ′ + 2τ⁻¹`. -/
theorem ModelSeq.ext_modelDet (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hτ : 0 < τ) (hτ1 : τ < 1)
    (h' : 0 < τ') (h1' : τ' < 1) :
    ModelDet p B A (fun n (u : DomLab 1 (ThetaExt p B A τ τA τ' Atoms) n) => u.1)
      (Kext τ τ₀ τ' + 2 * τ⁻¹) := by
  have h0 := H.tau_pos
  obtain ⟨k1, k2⟩ := inv_le_Kext hτ h0 H.tau_lt.le h' h1'.le
  have hτi : 0 < 2 * τ⁻¹ := by positivity
  have hk : τ₀⁻¹ ≤ Kext τ τ₀ τ' + 2 * τ⁻¹ := by linarith
  have hD : ∀ n (u : DomLab 1 (ThetaExt p B A τ τA τ' Atoms) n),
      DetBounds (B n) (A n) u.1 (mdet (B n) (A n) u.1) (Kext τ τ₀ τ' + 2 * τ⁻¹) := fun n u => by
    obtain ⟨_, _, y1, y2⟩ := H.at_size u.2.1
    exact ext_detBounds (H.symm_B n) (H.symm_A n)
      (isLimitLaw_detLaw (H.symm_B n) (H.symm_A n)) hτ hτ1.le h0 H.tau_lt.le h' h1'.le
      (H.norm_A n) (H.norm_B n) y1 y2 (ThetaExt.mem_ThetaOut u.2.2)
  refine ⟨by linarith, fun _ u => u.2.1, H.symm_B, H.symm_A, fun n => ?_, fun n => ?_,
    fun n => (H.norm_A n).trans hk, fun n => (H.norm_B n).trans hk, fun n u => (hD n u).im_z,
    fun n u => (hD n u).norm_z, fun n u => (hD n u).norm_M, fun n u => (hD n u).norm_R⟩
  · exact (H.aspect n).trans (mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg n))
  · have h2 : (n : ℝ) ≤ τ₀⁻¹ * p n := by
      rw [← div_eq_inv_mul, le_div_iff₀ h0, mul_comm]; exact H.aspect_low n
    exact h2.trans (mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _))

omit [∀ n, IsProbabilityMeasure (μ n)] in
/-- `Im m ≥ cη` and `Im h ≤ Cη` on `Θ^out`. -/
theorem ModelSeq.ext_im (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hτ : 0 < τ) (h' : 0 < τ') {n : ℕ}
    (hn : 1 ≤ n) {w : ℂ} (hw : w ∈ ThetaExt p B A τ τA τ' Atoms n) :
    τ₀ / (τ₀⁻¹ + imhH τ τ₀) ^ 2 * w.im ≤ (mdet (B n) (A n) w).im ∧
      (w - phi (A n) (mdet (B n) (A n) w)).im ≤ (τ₀⁻¹ + imhH τ τ₀) ^ 2 / τ' ^ 2 * w.im := by
  obtain ⟨_, _, y1, y2⟩ := H.at_size hn
  have h := ext_im_bounds (H.symm_B n) (H.symm_A n)
    (isLimitLaw_detLaw (H.symm_B n) (H.symm_A n)) hτ H.tau_pos H.tau_lt.le h' (H.norm_A n)
    (H.norm_B n) y1 y2 (ThetaExt.mem_ThetaOut hw)
  exact ⟨h.2.1, h.1.2⟩

omit [∀ n, IsProbabilityMeasure (μ n)] in
/-- Every matrix satisfying the bounded entry assumptions has the local laws on
the exterior domain with separation function one. -/
theorem ModelSeq.bddLaw_ext (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hτ : 0 < τ) (hτ1 : τ < 1)
    (h' : 0 < τ') (h1' : τ' < 1) :
    BddLaw.{v} p B A (fun _ _ => 1) 1 (ThetaExt p B A τ τA τ' Atoms) := by
  intro Ω' _ μ' _ Z' χ' C4' c' E hχ'
  have h0 := H.tau_pos
  have hH := imhH_pos hτ h0
  have M := (H.ext_modelDet (τA := τA) (Atoms := Atoms) hτ hτ1 h' h1').model_of_entries E hχ'
    (ThetaExt.eta_ge hτ)
  refine Model.local_law_out hτ hτ1 E.c_pos Atoms (fun n => (detLaw (B n) (A n)).support) M E hχ'
    (cm := τ₀ / (τ₀⁻¹ + imhH τ τ₀) ^ 2) (by positivity)
    (fun n hn w hw => (H.ext_im hτ h' hn hw).1) (fun n hn w hw w' _ hre him => ?_)
    (C := (τ₀⁻¹ + imhH τ τ₀) ^ 2 / τ' ^ 2) (by positivity)
    (fun n hn w hw => (H.ext_im hτ h' hn hw).2)
  obtain ⟨_, _, -⟩ := H.at_size hn
  exact im_mdet_div_le (H.symm_B n) (H.symm_A n) hre hw.1.1 him

/-- Under the standing assumptions, the exterior domain has anisotropic scale χ + Ψ
and averaged scale `χ²/(1 + χ) + 1/(nη)`, for any specified excluded atom set. -/
theorem local_law_exterior (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hτ : 0 < τ) (hτ1 : τ < 1)
    (h' : 0 < τ') (h1' : τ' < 1) :
    OrigLaw μ p B A Z χ (fun _ _ => 1) 1 (ThetaExt p B A τ τA τ' Atoms) :=
  law_transfer (H.ext_modelDet hτ hτ1 h' h1') H.c1 H.c4 H.C4_pos.le (ThetaExt.eta_ge hτ)
    (fun _ _ => zero_le_one) (H.bddLaw_ext hτ hτ1 h' h1')

end Main

end AnisotropicLocalLaws
