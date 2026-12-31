import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import AnisotropicLocalLaws.Fluctuation.TruncatedEntries
import AnisotropicLocalLaws.Probability.MomentCumulantRecursion

/-! # Characteristic-function cumulants

`kappa` defines cumulants through derivatives of the logarithm of the characteristic function.
`kappa_rec` proves the moment–cumulant recursion under a finite-moment hypothesis.
`kappa_eq_cumulant` identifies these cumulants with real cumulants for bounded variables.
`kappa_bound_four` and the related entry estimates bound higher cumulants under truncation.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators Topology ENNReal

namespace AnisotropicLocalLaws

section Kappa
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The characteristic function `t ↦ E e^{itξ}`. -/
noncomputable def chf (ξ : Ω → ℝ) (μ : Measure Ω) (t : ℝ) : ℂ :=
  ∫ ω, Complex.exp (t * ξ ω * Complex.I) ∂μ

/-- The cumulant `(-i)^k` times the `k`th derivative of `log E exp(itξ)` at zero. -/
noncomputable def kappa (k : ℕ) (ξ : Ω → ℝ) (μ : Measure Ω) : ℂ :=
  (-Complex.I) ^ k * iteratedDeriv k (fun t : ℝ => Complex.log (chf ξ μ t)) 0

theorem chf_zero [IsProbabilityMeasure μ] (ξ : Ω → ℝ) : chf ξ μ 0 = 1 := by
  simp [chf]

theorem kappa_zero [IsProbabilityMeasure μ] (ξ : Ω → ℝ) : kappa 0 ξ μ = 0 := by
  simp [kappa, chf_zero]

/-- `chf ξ μ` is the characteristic function of the law of `ξ`. -/
theorem chf_eq_charFun {ξ : Ω → ℝ} (hξ : AEMeasurable ξ μ) : chf ξ μ = charFun (μ.map ξ) := by
  funext t
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ => Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) (μ.map ξ) :=
    Continuous.aestronglyMeasurable (by fun_prop)
  rw [charFun_apply_real, integral_map hξ hmeas]
  rfl

theorem memLp_id_map {ξ : Ω → ℝ} (hm : AEStronglyMeasurable ξ μ) {k : ℕ}
    (h : Integrable (fun ω => |ξ ω| ^ k) μ) : MemLp id (k : ℝ≥0∞) (μ.map ξ) := by
  rw [memLp_map_measure_iff aestronglyMeasurable_id hm.aemeasurable, Function.id_comp]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using hm
  · rw [← integrable_norm_rpow_iff hm (by exact_mod_cast hk.ne') (ENNReal.natCast_ne_top k)]
    simpa [ENNReal.toReal_natCast, Real.rpow_natCast] using h

/-- The characteristic function of a variable with `E|ξ|^K < ∞` is of class `C^K`. -/
theorem contDiff_chf [IsFiniteMeasure μ] {ξ : Ω → ℝ} (hm : AEStronglyMeasurable ξ μ) {K : ℕ}
    (h : Integrable (fun ω => |ξ ω| ^ K) μ) : ContDiff ℝ K (chf ξ μ) := by
  rw [chf_eq_charFun hm.aemeasurable]
  exact contDiff_charFun (memLp_id_map hm h)

/-- `(d/dt)^k E e^{itξ} |_{t=0} = i^k E ξ^k` when `E|ξ|^k < ∞`. -/
theorem iteratedDeriv_chf_zero [IsFiniteMeasure μ] {ξ : Ω → ℝ} (hm : AEStronglyMeasurable ξ μ)
    {k : ℕ} (h : Integrable (fun ω => |ξ ω| ^ k) μ) :
    iteratedDeriv k (chf ξ μ) 0 = Complex.I ^ k * ((∫ ω, ξ ω ^ k ∂μ : ℝ) : ℂ) := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ => x ^ k) (μ.map ξ) :=
    Continuous.aestronglyMeasurable (by fun_prop)
  rw [chf_eq_charFun hm.aemeasurable, iteratedDeriv_charFun_zero (memLp_id_map hm h),
    integral_map hm.aemeasurable hmeas]

/-- Leibniz' rule for `φ' = (log φ)' φ` at `0`: for `φ` of class `C^K` with `φ(0) = 1` and
`n < K`, `φ^{(n+1)}(0) = Σ_{j ≤ n} C(n,j) (log φ)^{(j+1)}(0) φ^{(n-j)}(0)`. -/
theorem iteratedDeriv_succ_eq_sum_clog {φ : ℝ → ℂ} {K : ℕ} (hφ : ContDiff ℝ K φ) (hφ0 : φ 0 = 1)
    {n : ℕ} (hn : n < K) :
    iteratedDeriv (n + 1) φ 0 = ∑ j ∈ range (n + 1),
      (n.choose j : ℂ) * iteratedDeriv (j + 1) (fun t : ℝ => Complex.log (φ t)) 0 *
        iteratedDeriv (n - j) φ 0 := by
  have hslit : ∀ᶠ t in 𝓝 (0 : ℝ), φ t ∈ Complex.slitPlane := by
    have h1 : φ 0 ∈ Complex.slitPlane := by rw [hφ0]; exact Complex.one_mem_slitPlane
    exact hφ.continuous.continuousAt.eventually_mem (Complex.isOpen_slitPlane.mem_nhds h1)
  have hφ1 : ContDiff ℝ ((n : WithTop ℕ∞) + 1) φ :=
    hφ.of_le (by exact_mod_cast Nat.succ_le_of_lt hn)
  have hdiff : Differentiable ℝ φ := hφ1.differentiable (by simp)
  have hφn : ContDiffAt ℝ n φ 0 := (hφ.of_le (by exact_mod_cast hn.le)).contDiffAt
  have hdφ : ContDiffAt ℝ n (deriv φ) 0 := hφ1.deriv'.contDiffAt
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ → ℂ, ∀ t, ψ t = deriv φ t * (φ t)⁻¹ :=
    ⟨fun t => deriv φ t * (φ t)⁻¹, fun _ => rfl⟩
  have hψn : ContDiffAt ℝ n ψ 0 := by
    have h1 : ContDiffAt ℝ n (fun t => deriv φ t * (φ t)⁻¹) 0 :=
      hdφ.mul (hφn.inv (by rw [hφ0]; exact one_ne_zero))
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall hψ)
  have hL : deriv (fun t : ℝ => Complex.log (φ t)) =ᶠ[𝓝 0] ψ := by
    filter_upwards [hslit] with t ht
    rw [((hdiff t).hasDerivAt.clog_real ht).deriv, hψ, div_eq_mul_inv]
  have hφψ : deriv φ =ᶠ[𝓝 0] ψ * φ := by
    filter_upwards [hslit] with t ht
    rw [Pi.mul_apply, hψ, mul_assoc, inv_mul_cancel₀ (Complex.slitPlane_ne_zero ht), mul_one]
  rw [iteratedDeriv_succ', hφψ.iteratedDeriv_eq n, iteratedDeriv_mul hψn hφn]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iteratedDeriv_succ', hL.iteratedDeriv_eq j]

/-- For a variable with finite absolute moment of order `K`, the
characteristic-function cumulants satisfy the moment–cumulant recursion through order `K`. -/
theorem kappa_rec [IsProbabilityMeasure μ] {ξ : Ω → ℝ} (hm : AEStronglyMeasurable ξ μ) {K : ℕ}
    (h : Integrable (fun ω => |ξ ω| ^ K) μ) :
    MomCumRec (fun r => ∫ ω, ξ ω ^ r ∂μ) (fun k => kappa k ξ μ) K := by
  intro n hn
  have hder : ∀ k, k ≤ K →
      iteratedDeriv k (chf ξ μ) 0 = Complex.I ^ k * ((∫ ω, ξ ω ^ k ∂μ : ℝ) : ℂ) :=
    fun k hk => iteratedDeriv_chf_zero hm (integrable_abs_pow_of_le hm hk h)
  have hleib := iteratedDeriv_succ_eq_sum_clog (contDiff_chf hm h) (chf_zero ξ) hn
  rw [hder (n + 1) (Nat.succ_le_of_lt hn)] at hleib
  have hI : ∀ r : ℕ, (-Complex.I) ^ r * Complex.I ^ r = 1 := by
    intro r
    rw [← mul_pow, neg_mul, Complex.I_mul_I, neg_neg, one_pow]
  have key : ((∫ ω, ξ ω ^ (n + 1) ∂μ : ℝ) : ℂ) =
      (-Complex.I) ^ (n + 1) * (Complex.I ^ (n + 1) * ((∫ ω, ξ ω ^ (n + 1) ∂μ : ℝ) : ℂ)) := by
    rw [← mul_assoc, hI, one_mul]
  show ((∫ ω, ξ ω ^ (n + 1) ∂μ : ℝ) : ℂ) = ∑ j ∈ range (n + 1),
    (n.choose j : ℂ) * kappa (j + 1) ξ μ * ((∫ ω, ξ ω ^ (n - j) ∂μ : ℝ) : ℂ)
  rw [key, hleib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hsplit : (-Complex.I) ^ (n + 1) = (-Complex.I) ^ (j + 1) * (-Complex.I) ^ (n - j) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hder (n - j) (by omega), kappa, hsplit]
  linear_combination ((n.choose j : ℂ) * (-Complex.I) ^ (j + 1) *
    iteratedDeriv (j + 1) (fun t : ℝ => Complex.log (chf ξ μ t)) 0 *
    ((∫ ω, ξ ω ^ (n - j) ∂μ : ℝ) : ℂ)) * hI (n - j)

/-- The characteristic-function cumulant has zero imaginary part when the
corresponding absolute moment is finite. -/
theorem kappa_im [IsProbabilityMeasure μ] {ξ : Ω → ℝ} (hm : AEStronglyMeasurable ξ μ) {k : ℕ}
    (h : Integrable (fun ω => |ξ ω| ^ k) μ) : (kappa k ξ μ).im = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [kappa_zero, Complex.zero_im]
  · obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    exact (kappa_rec hm h).im_eq_zero (by simp) n (Nat.lt_succ_self n)

theorem chf_congr {ξ ξ' : Ω → ℝ} (h : ξ =ᵐ[μ] ξ') : chf ξ μ = chf ξ' μ := by
  funext t
  unfold chf
  refine integral_congr_ae ?_
  filter_upwards [h] with ω hω
  rw [hω]

/-- Characteristic-function cumulants are unchanged by almost sure equality. -/
theorem kappa_congr {ξ ξ' : Ω → ℝ} (h : ξ =ᵐ[μ] ξ') (k : ℕ) : kappa k ξ μ = kappa k ξ' μ := by
  unfold kappa
  rw [chf_congr h]

/-- Real cumulants are unchanged by almost sure equality. -/
theorem cumulant_congr {ξ ξ' : Ω → ℝ} (h : ξ =ᵐ[μ] ξ') (k : ℕ) :
    CumulantRecursion.cumulant k ξ μ = CumulantRecursion.cumulant k ξ' μ := by
  have e : cgf ξ μ = cgf ξ' μ := by
    funext t
    rw [cgf, cgf, mgf_congr h]
  unfold CumulantRecursion.cumulant
  rw [e]

end Kappa

/-! ### Bounded variables: the two cumulants agree -/

section Bounded
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem integrable_abs_pow_of_bdd {ξ : Ω → ℝ} {χ : ℝ} (hm : AEStronglyMeasurable ξ μ)
    (hb : ∀ ω, |ξ ω| ≤ χ) (k : ℕ) : Integrable (fun ω => |ξ ω| ^ k) μ := by
  refine Integrable.of_bound ((continuous_abs.pow k).comp_aestronglyMeasurable hm) (χ ^ k)
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_pow, abs_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hb ω) k

/-- For a bounded variable, the real cumulants satisfy the moment–cumulant recursion. -/
theorem cumulant_rec {ξ : Ω → ℝ} {χ : ℝ} (hm : AEStronglyMeasurable ξ μ)
    (hb : ∀ ω, |ξ ω| ≤ χ) (K : ℕ) :
    MomCumRec (fun r => ∫ ω, ξ ω ^ r ∂μ) (fun k => ((CumulantRecursion.cumulant k ξ μ : ℝ) : ℂ)) K := by
  intro n _
  have hx := Lyapunov.zero_mem_interior_expSet hm hb
  have hrec := CumulantRecursion.moment_succ_eq_sum_cumulant_mul_moment (μ := μ) (X := ξ) hx n
  simp only [Pi.pow_apply] at hrec
  show ((∫ ω, ξ ω ^ (n + 1) ∂μ : ℝ) : ℂ) = ∑ j ∈ range (n + 1),
    (n.choose j : ℂ) * ((CumulantRecursion.cumulant (j + 1) ξ μ : ℝ) : ℂ) *
      ((∫ ω, ξ ω ^ (n - j) ∂μ : ℝ) : ℂ)
  rw [hrec, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_natCast]

/-- For a bounded measurable variable on a probability space, the
characteristic-function cumulant equals the complex embedding of the real cumulant. -/
theorem kappa_eq_cumulant {ξ : Ω → ℝ} {χ : ℝ} (hm : AEStronglyMeasurable ξ μ)
    (hb : ∀ ω, |ξ ω| ≤ χ) (k : ℕ) :
    kappa k ξ μ = ((CumulantRecursion.cumulant k ξ μ : ℝ) : ℂ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [kappa_zero, CumulantRecursion.cumulant, iteratedDeriv_zero, cgf_zero, Complex.ofReal_zero]
  · obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    exact MomCumRec.unique (by simp) (kappa_rec hm (integrable_abs_pow_of_bdd hm hb (n + 1)))
      (cumulant_rec hm hb (n + 1)) n (Nat.lt_succ_self n)

/-- For an almost surely bounded measurable variable, the characteristic-function
cumulant equals the complex embedding of the real cumulant. -/
theorem kappa_eq_cumulant_ae {ξ : Ω → ℝ} {χ : ℝ} (hm : AEStronglyMeasurable ξ μ)
    (hb : ∀ᵐ ω ∂μ, |ξ ω| ≤ χ) (k : ℕ) :
    kappa k ξ μ = ((CumulantRecursion.cumulant k ξ μ : ℝ) : ℂ) := by
  obtain ⟨ω0, hω0⟩ := hb.exists
  have hχ : 0 ≤ χ := (abs_nonneg _).trans hω0
  have he : ξ =ᵐ[μ] fun ω => max (-χ) (min (ξ ω) χ) := by
    filter_upwards [hb] with ω hω
    have h1 := abs_le.mp hω
    rw [min_eq_left h1.2, max_eq_right h1.1]
  have hb' : ∀ ω, |max (-χ) (min (ξ ω) χ)| ≤ χ := fun ω =>
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  rw [kappa_congr he, cumulant_congr he]
  exact kappa_eq_cumulant (hm.congr he) hb' k

/-- For an entry satisfying `EntryLaw`, the third cumulant has norm at most
`Ccum C4 3 * n^(-3/2)` when `n ≥ 1` and `C4 ≥ 0`. -/
theorem kappa_bound_three {ξ : Ω → ℝ} {n : ℕ} {χ C4 : ℝ} (hn : 1 ≤ n) (hC : 0 ≤ C4)
    (h : EntryLaw μ ξ n χ C4) :
    ‖kappa 3 ξ μ‖ ≤ Ccum C4 3 * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  rw [kappa_eq_cumulant h.meas h.bdd, Complex.norm_real, Real.norm_eq_abs]
  exact cumulant_bound_three hn hC h

/-- For an entry satisfying `EntryLaw`, the cumulant of order `k ≥ 4` has norm
at most `Ccum C4 k * n⁻² * χ^(k - 4)` when `n ≥ 1` and `C4 ≥ 0`. -/
theorem kappa_bound_four {ξ : Ω → ℝ} {n : ℕ} {χ C4 : ℝ} (hn : 1 ≤ n) (hC : 0 ≤ C4)
    (h : EntryLaw μ ξ n χ C4) (k : ℕ) (hk : 4 ≤ k) :
    ‖kappa k ξ μ‖ ≤ Ccum C4 k * ((n : ℝ) ^ (-(2 : ℝ)) * χ ^ (k - 4)) := by
  rw [kappa_eq_cumulant h.meas h.bdd, Complex.norm_real, Real.norm_eq_abs]
  exact cumulant_bound_four hn hC h k hk

end Bounded

/-! ### Cumulants of truncated matrix entries -/

section Model
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {p : ℕ → ℕ}
  {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ} {χ : ℕ → ℝ} {C4 cχ : ℝ}

/-- Under the pointwise entry bound, each third cumulant has norm at most
`Ccum C4 3 * n^(-3/2)`. -/
theorem Entries.kappa_bound_three (E : Entries μ p Z χ C4 cχ) (n : ℕ) (a : Fin n)
    (b : Fin (p n)) :
    ‖kappa 3 (fun ω => Z n ω a b) (μ n)‖ ≤ Ccum C4 3 * (n : ℝ) ^ (-(3 / 2 : ℝ)) :=
  AnisotropicLocalLaws.kappa_bound_three (Nat.one_le_of_lt a.2) E.C4_nonneg (E.law n a b)

/-- Under the pointwise entry bound, each cumulant of order `k ≥ 4` has norm
at most `Ccum C4 k * n⁻² * χ^(k - 4)`. -/
theorem Entries.kappa_bound_four (E : Entries μ p Z χ C4 cχ) (n : ℕ) (a : Fin n)
    (b : Fin (p n)) (k : ℕ) (hk : 4 ≤ k) :
    ‖kappa k (fun ω => Z n ω a b) (μ n)‖ ≤
      Ccum C4 k * ((n : ℝ) ^ (-(2 : ℝ)) * χ n ^ (k - 4)) :=
  AnisotropicLocalLaws.kappa_bound_four (Nat.one_le_of_lt a.2) E.C4_nonneg (E.law n a b) k hk

end Model

end AnisotropicLocalLaws
