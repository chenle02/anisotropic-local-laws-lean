import Mathlib.MeasureTheory.Integral.Pi
import AnisotropicLocalLaws.Fluctuation.TruncatedEntries
import AnisotropicLocalLaws.Probability.UniformSelection

/-! # Model assumptions and independent sign examples

`ModelAt` records symmetry, independent identically distributed centered entries,
variance 1/n, fourth moments, matrix norm bounds, aspect ratio bounds, and entry tails.
`radModel` gives independent normalized signs with A = I and B = 0.
`modelAt_fill` supplies an admissible model at every size.
`model_uwhp` turns sequencewise high probability into a uniform statement over models.
-/

open MeasureTheory Filter ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator BigOperators ENNReal

universe u w

namespace AnisotropicLocalLaws

/-- The standing assumptions at one size, including independent identically distributed
centered entries of variance 1/n, fourth moments, bounded matrix norms and aspect ratio,
and stochastic control of the largest entry by χ with threshold function r. -/
structure ModelAt {n : ℕ} (M : RowModel.{u} n) (τ₀ C4 cχ : ℝ) (r : ℝ → ℝ → ℕ) : Prop where
  symm_B : M.Bᵀ = M.B
  symm_A : M.Aᵀ = M.A
  meas : ∀ a b, Measurable fun ω => M.Z ω a b
  int4 : ∀ a b, Integrable (fun ω => M.Z ω a b ^ 4) M.μ
  mean : ∀ a b, ∫ ω, M.Z ω a b ∂M.μ = 0
  var : ∀ a b, ∫ ω, M.Z ω a b ^ 2 ∂M.μ = (n : ℝ)⁻¹
  fourth : ∀ a b, ∫ ω, M.Z ω a b ^ 4 ∂M.μ ≤ C4 / (n : ℝ) ^ 2
  indep : iIndepFun (fun (q : Fin n × Fin M.p) ω => M.Z ω q.1 q.2) M.μ
  ident : ∀ q q' : Fin n × Fin M.p,
    IdentDistrib (fun ω => M.Z ω q.1 q.2) (fun ω => M.Z ω q'.1 q'.2) M.μ M.μ
  norm_A_low : 1 ≤ n → τ₀ ≤ ‖cx M.A‖
  norm_A : ‖cx M.A‖ ≤ τ₀⁻¹
  norm_B : ‖cx M.B‖ ≤ τ₀⁻¹
  aspect_low : τ₀ * n ≤ M.p
  aspect : (M.p : ℝ) ≤ τ₀⁻¹ * n
  chi_low : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ M.χ
  chi_high : M.χ ≤ (n : ℝ) ^ (-cχ)
  supp : SDomAt M.μ (U := Unit) (fun _ ω => ⨆ q : Fin n × Fin M.p, |M.Z ω q.1 q.2|)
    (fun _ _ => M.χ) r n

/-! ### Independent signs -/

/-- The fair coin on `ULift Bool`, in any universe. -/
noncomputable def coin : Measure (ULift.{u} Bool) :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac ⟨true⟩ + (2 : ℝ≥0∞)⁻¹ • Measure.dirac ⟨false⟩

instance coin_isProbabilityMeasure : IsProbabilityMeasure coin.{u} := ⟨by simp [coin, ENNReal.inv_two_add_inv_two]⟩

/-- `± t`. -/
def sgn (t : ℝ) (b : ULift.{u} Bool) : ℝ := if b.down then t else -t

theorem sgn_measurable (t : ℝ) : Measurable (sgn.{u} t) :=
  (measurable_of_countable fun b : Bool => if b then t else -t).comp measurable_down

theorem abs_sgn (t : ℝ) (b : ULift.{u} Bool) : |sgn t b| = |t| := by
  unfold sgn; split <;> simp

theorem integral_coin (f : ULift.{u} Bool → ℝ) (hf : Measurable f) :
    ∫ b, f b ∂coin = (f ⟨true⟩ + f ⟨false⟩) / 2 := by
  have h : ∀ b : ULift.{u} Bool, Integrable f ((2 : ℝ≥0∞)⁻¹ • Measure.dirac b) := fun b =>
    (integrable_dirac' hf.stronglyMeasurable (by simp)).smul_measure (by simp)
  rw [coin, integral_add_measure (h _) (h _), integral_smul_measure, integral_smul_measure,
    integral_dirac' _ _ hf.stronglyMeasurable, integral_dirac' _ _ hf.stronglyMeasurable]
  simp
  ring

/-- The model with equal dimensions, A = I, B = 0, and independent signs `±n⁻¹ᐟ²`. -/
noncomputable def radModel (n : ℕ) : RowModel.{u} n where
  Ω := Fin n × Fin n → ULift.{u} Bool
  μ := Measure.pi fun _ => coin
  p := n
  B := 0
  A := 1
  Z := fun ω => Matrix.of fun a b => sgn ((n : ℝ) ^ (-(1 / 2 : ℝ))) (ω (a, b))
  χ := (n : ℝ) ^ (-(1 / 2 : ℝ))

theorem radModel_integral (n : ℕ) (a b : Fin n) (g : ℝ → ℝ) (hg : Measurable g) :
    ∫ ω, g ((radModel.{u} n).Z ω a b) ∂(radModel.{u} n).μ =
      (g ((n : ℝ) ^ (-(1 / 2 : ℝ))) + g (-(n : ℝ) ^ (-(1 / 2 : ℝ)))) / 2 := by
  have h1 : Measurable fun x : ULift.{u} Bool => g (sgn ((n : ℝ) ^ (-(1 / 2 : ℝ))) x) :=
    hg.comp (sgn_measurable _)
  have h := integral_comp_eval (μ := fun _ : Fin n × Fin n => coin.{u}) (i := (a, b))
    h1.aestronglyMeasurable
  refine h.trans ((integral_coin _ h1).trans ?_)
  simp [sgn]

theorem half_sq (n : ℕ) : ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (n : ℝ)⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n), ← Real.rpow_neg_one]
  norm_num

/-- The independent sign model satisfies the model assumptions at every size for
`0 < τ₀ ≤ 1`, `C4 ≥ 1`, and `0 < cχ ≤ 1/2`, with any threshold function r. -/
theorem radModel_modelAt {τ₀ C4 cχ : ℝ} (hτ : 0 < τ₀) (hτ1 : τ₀ ≤ 1) (hC4 : 1 ≤ C4)
    (hc : 0 < cχ) (hc2 : cχ ≤ 1 / 2) (r : ℝ → ℝ → ℕ) (n : ℕ) :
    ModelAt (radModel.{u} n) τ₀ C4 cχ r := by
  set t : ℝ := (n : ℝ) ^ (-(1 / 2 : ℝ)) with ht
  have ht0 : 0 ≤ t := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hinv : 1 ≤ τ₀⁻¹ := (one_le_inv₀ hτ).mpr hτ1
  have hmeas : ∀ a b : Fin n, Measurable fun ω => (radModel.{u} n).Z ω a b := fun a b =>
    (sgn_measurable t).comp (measurable_pi_apply (a, b))
  have habs : ∀ ω (a b : Fin n), |(radModel.{u} n).Z ω a b| = t := fun ω a b =>
    (abs_sgn t _).trans (abs_of_nonneg ht0)
  have h4 : t ^ 4 = 1 / (n : ℝ) ^ 2 := by
    rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, half_sq, inv_pow, one_div]
  refine
    { symm_B := Matrix.transpose_zero
      symm_A := Matrix.transpose_one
      meas := hmeas
      int4 := fun a b => ?_
      mean := fun a b => ?_
      var := fun a b => ?_
      fourth := fun a b => ?_
      indep := ?_
      ident := fun q q' => ?_
      norm_A_low := fun hn => ?_
      norm_A := ?_
      norm_B := ?_
      aspect_low := ?_
      aspect := ?_
      chi_low := le_rfl
      chi_high := ?_
      supp := fun ε hε D hD _ _ => ?_ }
  · refine Integrable.of_bound ((hmeas a b).pow_const 4).aestronglyMeasurable (t ^ 4)
      (Eventually.of_forall fun ω => ?_)
    exact (norm_pow _ 4).trans_le (pow_le_pow_left₀ (norm_nonneg _) (habs ω a b).le 4)
  · refine (radModel_integral n a b (fun x => x) measurable_id).trans ?_
    ring
  · refine (radModel_integral n a b (fun x => x ^ 2) (by fun_prop)).trans ?_
    rw [← half_sq n]
    ring
  · refine (radModel_integral n a b (fun x => x ^ 4) (by fun_prop)).trans_le ?_
    have e : (t ^ 4 + (-t) ^ 4) / 2 = 1 / (n : ℝ) ^ 2 := by rw [← h4]; ring
    refine e.trans_le ?_
    gcongr
  · exact iIndepFun_pi (μ := fun _ : Fin n × Fin n => coin.{u}) (X := fun _ => sgn t)
      fun _ => (sgn_measurable t).aemeasurable
  · refine ⟨(hmeas q.1 q.2).aemeasurable, (hmeas q'.1 q'.2).aemeasurable, ?_⟩
    have e : ∀ q : Fin n × Fin n,
        Measure.map (fun ω => (radModel.{u} n).Z ω q.1 q.2) (radModel.{u} n).μ =
          Measure.map (sgn.{u} t) coin := fun q => by
      have h := (measurePreserving_eval (fun _ : Fin n × Fin n => coin.{u}) q).map_eq
      calc _ = Measure.map (sgn.{u} t)
            (Measure.map (Function.eval q) (Measure.pi fun _ : Fin n × Fin n => coin.{u})) :=
            (Measure.map_map (sgn_measurable t) (measurable_pi_apply q)).symm
        _ = _ := by rw [h]
    exact (e q).trans (e q').symm
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have e : cx (radModel.{u} n).A = (1 : Matrix (Fin n) (Fin n) ℂ) :=
      Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one
    rw [e, norm_one]
    exact hτ1
  · have e : cx (radModel.{u} n).A = (1 : Matrix (Fin n) (Fin n) ℂ) :=
      Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one
    rw [e]
    exact matrix_identity_norm_le_one.trans hinv
  · have e : cx (radModel.{u} n).B = (0 : Matrix (Fin n) (Fin n) ℂ) :=
      Matrix.map_zero _ Complex.ofReal_zero
    exact ((congrArg norm e).trans norm_zero).trans_le (by linarith)
  · exact mul_le_of_le_one_left (Nat.cast_nonneg n) hτ1
  · exact le_mul_of_one_le_left (Nat.cast_nonneg n) hinv
  · change t ≤ _
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [ht, h, Nat.cast_zero, Real.zero_rpow (by norm_num), Real.zero_rpow (by linarith)]
    · exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h) (by linarith)
  · have hs : {ω : (radModel.{u} n).Ω | (n : ℝ) ^ ε * (radModel.{u} n).χ <
        ⨆ q : Fin n × Fin (radModel.{u} n).p, |(radModel.{u} n).Z ω q.1 q.2|} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      refine Real.iSup_le (fun q => ?_) (mul_nonneg (by positivity) ht0)
      refine (habs ω q.1 q.2).trans_le ?_
      have hn : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.zero_le _).trans_lt q.1.isLt
      exact le_mul_of_one_le_left ht0 (Real.one_le_rpow hn hε.le)
    refine (congrArg (radModel.{u} n).μ.real hs).trans_le ?_
    rw [measureReal_empty]
    positivity

/-- For the stated constants, an admissible model exists at every size. -/
theorem modelAt_fill {τ₀ C4 cχ : ℝ} (hτ : 0 < τ₀) (hτ1 : τ₀ ≤ 1) (hC4 : 1 ≤ C4) (hc : 0 < cχ)
    (hc2 : cχ ≤ 1 / 2) (r : ℝ → ℝ → ℕ) :
    ∀ n, ∃ M : RowModel.{u} n, ModelAt M τ₀ C4 cχ r :=
  fun n => ⟨radModel n, radModel_modelAt hτ hτ1 hC4 hc hc2 r n⟩

/-- A high probability statement valid for every sequence satisfying the standing
assumptions is uniform over all models with the same constants and tail thresholds. -/
theorem model_uwhp {τ₀ C4 cχ : ℝ} (hτ : 0 < τ₀) (hτ1 : τ₀ ≤ 1) (hC4 : 1 ≤ C4) (hc : 0 < cχ)
    (hc2 : cχ ≤ 1 / 2) (r : ℝ → ℝ → ℕ) {Ξ : ∀ n (M : RowModel.{u} n), Set M.Ω}
    (h : ∀ s : ∀ n, RowModel.{u} n, (∀ n, ModelAt (s n) τ₀ C4 cχ r) →
      WHP (fun n => (s n).μ) (fun n => Ξ n (s n))) :
    UWHP (fun _ M => ModelAt M τ₀ C4 cχ r) Ξ :=
  (uwhp_iff (modelAt_fill hτ hτ1 hC4 hc hc2 r)).mpr h

end AnisotropicLocalLaws
