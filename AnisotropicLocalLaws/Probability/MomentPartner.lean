import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import AnisotropicLocalLaws.Probability.ThreePointLaw

/-! # A bounded law matching four moments

`pearson_moment_feasibility` relates the third and fourth moments at mean zero and variance one.
`moment_partner_support_points` constructs two bounded support parameters.
`momentPartnerPMF` defines a three-point probability law, and
`compact_four_moment_partner` matches four moments with a uniformly bounded variable.
-/

open MeasureTheory
open scoped BigOperators ENNReal

namespace AnisotropicLocalLaws

theorem fourth_moment_lower_powers_integrable
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (Y : Ω → ℝ) (hY : MemLp Y 4 μ) (j : ℕ) (hj : j ≤ 4) :
    Integrable (fun ω => Y ω^j) μ := by
  have hn := integrable_norm_pow_of_le hY.aestronglyMeasurable hj
    (hY.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0))
  apply (integrable_norm_iff (hY.aestronglyMeasurable.pow j)).mp
  simpa only [Pi.pow_apply, norm_pow] using hn

theorem pearson_square_identity
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (hY : MemLp Y 4 μ)
    (hmean : ∫ ω, Y ω ∂μ = 0) (hvar : ∫ ω, Y ω^2 ∂μ = 1) :
    let m := ∫ ω, Y ω^3 ∂μ
    let k := ∫ ω, Y ω^4 ∂μ
    (∫ ω, (Y ω^2-m*Y ω-1)^2 ∂μ) = k-m^2-1 := by
  intro m k
  have h1 : Integrable Y μ := by simpa using fourth_moment_lower_powers_integrable μ Y hY 1 (by norm_num)
  have h2 := fourth_moment_lower_powers_integrable μ Y hY 2 (by norm_num)
  have h3 := fourth_moment_lower_powers_integrable μ Y hY 3 (by norm_num)
  have h4 := fourth_moment_lower_powers_integrable μ Y hY 4 (by norm_num)
  have hc3 := h3.const_mul (-2*m)
  have hc2 := h2.const_mul (m^2-2)
  have hc1 := h1.const_mul (2*m)
  have hi4 := integral_add h4 hc3
  have hi3 := integral_add (h4.add hc3) hc2
  have hi2 := integral_add ((h4.add hc3).add hc2) hc1
  have hi1 := integral_add (((h4.add hc3).add hc2).add hc1) (integrable_const (1 : ℝ))
  simp only [Pi.add_apply] at hi1 hi2 hi3 hi4
  calc
    _ = ∫ ω, Y ω^4+(-2*m)*Y ω^3+(m^2-2)*Y ω^2+(2*m)*Y ω+1 ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun ω => by ring)
    _ = k-m^2-1 := by
      rw [hi1, hi2, hi3, hi4]
      simp only [integral_const_mul, integral_const, probReal_univ, one_smul, hmean, hvar]
      dsimp only [m,k]
      ring

theorem pearson_moment_feasibility
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (hY : MemLp Y 4 μ)
    (hmean : ∫ ω, Y ω ∂μ = 0) (hvar : ∫ ω, Y ω^2 ∂μ = 1) :
    1 ≤ (∫ ω, Y ω^4 ∂μ)-(∫ ω, Y ω^3 ∂μ)^2 := by
  have hp : 0 ≤ ∫ ω, (Y ω^2-(∫ ω, Y ω^3 ∂μ)*Y ω-1)^2 ∂μ :=
    integral_nonneg (fun ω => sq_nonneg _)
  rw [pearson_square_identity μ Y hY hmean hvar] at hp
  linarith

theorem moment_partner_support_points (m k C : ℝ)
    (hv : 1 ≤ k-m^2) (hk : k ≤ C) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a*b = k-m^2 ∧ b-a = m ∧
      a^2-a*b+b^2 = k ∧ a ≤ 2*Real.sqrt C ∧ b ≤ 2*Real.sqrt C := by
  let d := Real.sqrt (m^2+4*(k-m^2))
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hrad : 0 ≤ m^2+4*(k-m^2) := by nlinarith [sq_nonneg m]
  have hds : d^2 = m^2+4*(k-m^2) := Real.sq_sqrt hrad
  have hm : m < d := by nlinarith
  have hnm : -m < d := by nlinarith
  have hC : 0 ≤ C := by nlinarith [sq_nonneg m]
  have hdc : d ≤ 2*Real.sqrt C := by
    nlinarith [Real.sqrt_nonneg C, Real.sq_sqrt hC, sq_nonneg m]
  refine ⟨(d-m)/2, (d+m)/2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

noncomputable def momentPartnerWeights (a b : ℝ) : Fin 3 → ℝ :=
  ![1/(a*(a+b)), 1-1/(a*b), 1/(b*(a+b))]

noncomputable def momentPartnerValues (a b : ℝ) : Fin 3 → ℝ := ![-a,0,b]

theorem momentPartnerWeights_nonnegative (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hab : 1 ≤ a*b) (i : Fin 3) :
    0 ≤ momentPartnerWeights a b i := by
  obtain ⟨h0,h1,h2⟩ := three_point_weights_nonnegative a b ha hb hab
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem momentPartnerWeights_sum (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∑ i, momentPartnerWeights a b i = 1 := by
  simpa [momentPartnerWeights, Fin.sum_univ_succ, add_assoc] using
    (three_point_moment_identities a b ha hb).1

noncomputable def momentPartnerPMF (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hab : 1 ≤ a*b) : PMF (Fin 3) :=
  PMF.ofFintype (fun i => ENNReal.ofReal (momentPartnerWeights a b i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => momentPartnerWeights_nonnegative a b ha hb hab i),
      momentPartnerWeights_sum a b ha hb, ENNReal.ofReal_one])

theorem momentPartner_integral (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hab : 1 ≤ a*b) (f : Fin 3 → ℝ) :
    (∫ i, f i ∂(momentPartnerPMF a b ha hb hab).toMeasure) =
      (1/(a*(a+b)))*f 0+(1-1/(a*b))*f 1+(1/(b*(a+b)))*f 2 := by
  rw [PMF.integral_eq_sum]
  change (∑ i, (ENNReal.ofReal (momentPartnerWeights a b i)).toReal • f i) = _
  simp_rw [ENNReal.toReal_ofReal (momentPartnerWeights_nonnegative a b ha hb hab _)]
  simp [Fin.sum_univ_succ, momentPartnerWeights, smul_eq_mul, add_assoc]

theorem momentPartner_positive_moment (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hab : 1 ≤ a*b) (j : ℕ) (hj : 0 < j) :
    (∫ i, (momentPartnerValues a b i)^j ∂(momentPartnerPMF a b ha hb hab).toMeasure) =
      (-a)^j/(a*(a+b))+b^j/(b*(a+b)) := by
  rw [momentPartner_integral]
  change (1/(a*(a+b)))*(-a)^j+(1-1/(a*b))*(0 : ℝ)^j+
    (1/(b*(a+b)))*b^j = _
  rw [zero_pow (ne_of_gt hj), mul_zero, add_zero]
  ring

theorem momentPartner_first_four (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hab : 1 ≤ a*b) :
    let μ := (momentPartnerPMF a b ha hb hab).toMeasure
    let Z := momentPartnerValues a b
    (∫ i, Z i ∂μ) = 0 ∧ (∫ i, Z i^2 ∂μ) = 1 ∧
    (∫ i, Z i^3 ∂μ) = b-a ∧ (∫ i, Z i^4 ∂μ) = a^2-a*b+b^2 := by
  obtain ⟨_,h1,h2,h3,h4⟩ := three_point_moment_identities a b ha hb
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hh := momentPartner_positive_moment a b ha hb hab 1 (by norm_num)
    simp only [pow_one] at hh
    exact hh.trans h1
  · exact (momentPartner_positive_moment a b ha hb hab 2 (by norm_num)).trans h2
  · exact (momentPartner_positive_moment a b ha hb hab 3 (by norm_num)).trans h3
  · exact (momentPartner_positive_moment a b ha hb hab 4 (by norm_num)).trans h4

theorem memLp_four_of_integrable_fourth
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Y : Ω → ℝ)
    (hY : AEStronglyMeasurable Y μ) (hfour : Integrable (fun ω => Y ω^4) μ) :
    MemLp Y 4 μ := by
  rw [← integrable_norm_rpow_iff hY (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by norm_num)]
  simpa [norm_pow] using hfour.norm

theorem compact_four_moment_partner
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (hY : AEStronglyMeasurable Y μ)
    (hfour : Integrable (fun ω => Y ω^4) μ)
    (hmean : ∫ ω, Y ω ∂μ = 0) (hvar : ∫ ω, Y ω^2 ∂μ = 1)
    (C : ℝ) (hbound : (∫ ω, Y ω^4 ∂μ) ≤ C) :
    ∃ p : PMF (Fin 3), ∃ Z : Fin 3 → ℝ,
      Measurable Z ∧ (∀ i, |Z i| ≤ 2*Real.sqrt C) ∧
      (∫ i, Z i ∂p.toMeasure) = ∫ ω, Y ω ∂μ ∧
      (∫ i, Z i^2 ∂p.toMeasure) = ∫ ω, Y ω^2 ∂μ ∧
      (∫ i, Z i^3 ∂p.toMeasure) = ∫ ω, Y ω^3 ∂μ ∧
      (∫ i, Z i^4 ∂p.toMeasure) = ∫ ω, Y ω^4 ∂μ := by
  have hLp := memLp_four_of_integrable_fourth μ Y hY hfour
  have hv := pearson_moment_feasibility μ Y hLp hmean hvar
  obtain ⟨a,b,ha,hb,hab,hd,hk,haC,hbC⟩ :=
    moment_partner_support_points (∫ ω, Y ω^3 ∂μ) (∫ ω, Y ω^4 ∂μ) C hv hbound
  have hab1 : 1 ≤ a*b := by rw [hab]; exact hv
  obtain ⟨hm1,hm2,hm3,hm4⟩ := momentPartner_first_four a b ha hb hab1
  refine ⟨momentPartnerPMF a b ha hb hab1, momentPartnerValues a b,
    measurable_of_finite _, ?_,
    hm1.trans hmean.symm, hm2.trans hvar.symm, hm3.trans hd, hm4.trans hk⟩
  intro i
  fin_cases i
  · simpa [momentPartnerValues, abs_of_pos ha] using haC
  · simp [momentPartnerValues, Real.sqrt_nonneg C]
  · simpa [momentPartnerValues, abs_of_pos hb] using hbC

end AnisotropicLocalLaws
