import AnisotropicLocalLaws.SampleNorm.Deletion
import AnisotropicLocalLaws.SampleNorm.LogOrderChain
import AnisotropicLocalLaws.SampleNorm.WalkShapeCount

/-! # Trace moments and tails for bounded samples

`SampleModel` collects bounded independent centred entries, variance and dimension assumptions.
`SampleNormHypotheses` adds the threshold, order, size and walk-count bounds.
`sample_norm_deterministic` gives moment, norm tail and simultaneous deletion bounds.
`sample_norm_tail_eventually` gives the tail estimate uniformly over sufficiently large models.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws.NormBound

open AnisotropicLocalLaws.SampleDilation AnisotropicLocalLaws.WalkExpansion AnisotropicLocalLaws.WalkShapeCount

/-! ### Moment order and walk count -/

/-- The logarithmic order constant `(D + 2) / log(K / (2√Casp))`. -/
noncomputable def orderConstant (K Casp D : ℝ) : ℝ :=
  (D + 2) / Real.log (K / (2 * Real.sqrt Casp))

/-- The ordered-walk bound of Erdős, Knowles and collaborators at order k:
`|W(k,v)| ≤ choose(k, 2v - 2) v^{2(k - 2(v - 1))} 2^{2v - 2}` for admissible v. -/
def WalkCountBound (k : ℕ) : Prop :=
  ∀ v, 1 ≤ v → 2 * (v - 1) ≤ k →
    (walkSet k v).card ≤ k.choose (2 * v - 2) * v ^ (2 * (k - 2 * (v - 1))) * 2 ^ (2 * v - 2)

/-- `log (K / (2 √C_asp)) > 0` as soon as `K > 2 √C_asp` and `C_asp ≥ 1`. -/
theorem log_ratio_pos {Casp K : ℝ} (hCasp : 1 ≤ Casp) (hK : 2 * Real.sqrt Casp < K) :
    0 < Real.log (K / (2 * Real.sqrt Casp)) := by
  have hs : 0 < Real.sqrt Casp := Real.sqrt_pos.mpr (by linarith)
  apply Real.log_pos
  rw [lt_div_iff₀ (by positivity)]
  linarith

/-- `C_D > 0` for `K > 2 √C_asp`, `C_asp ≥ 1` and `D > 0`. -/
theorem orderConstant_pos {Casp K D : ℝ} (hCasp : 1 ≤ Casp)
    (hK : 2 * Real.sqrt Casp < K) (hD : 0 < D) : 0 < orderConstant K Casp D := by
  unfold orderConstant
  have := log_ratio_pos hCasp hK
  positivity

/-! ### The hypothesis bundle -/

/-- Measurable, independent, centred entries with second moment 1/N, bounded by q;
a positive decay exponent with `q ≤ N^{-φ}`; nonempty dimensions and a bound
`(number of rows + number of columns)/N ≤ Casp`, with `Casp ≥ 1`. -/
structure SampleModel {Ω n p : Type*} [MeasurableSpace Ω] [Fintype n] [Fintype p]
    (μ : Measure Ω) (x : n × p → Ω → ℝ) (N q φ Casp : ℝ) : Prop where
  /-- Every entry is measurable. -/
  meas : ∀ e, Measurable (x e)
  /-- Every entry is centred. -/
  cent : ∀ e, ∫ ω, x e ω ∂μ = 0
  /-- Every entry has second moment 1/N. -/
  var : ∀ e, ∫ ω, x e ω ^ 2 ∂μ = 1 / N
  /-- Every entry has absolute value at most q almost surely. -/
  bdd : ∀ e, ∀ᵐ ω ∂μ, |x e ω| ≤ q
  /-- The entries are mutually independent. -/
  indep : iIndepFun x μ
  /-- The row and column index types are nonempty. -/
  nonempty : Nonempty (n × p)
  /-- The decay exponent is positive. -/
  phi_pos : 0 < φ
  /-- The support bound satisfies `q ≤ N^{-φ}`. -/
  q_small : q ≤ N ^ (-φ)
  /-- The sum of the row and column dimensions, divided by N, is at most Casp. -/
  asp : ((Fintype.card p + Fintype.card n : ℕ) : ℝ) / N ≤ Casp
  /-- Casp is at least one. -/
  asp_one : 1 ≤ Casp

/-- SampleModel together with `K > 2√Casp`, a positive failure exponent, an even order
at least `orderConstant K Casp D * log N`, explicit size and decay bounds,
and the ordered-walk count bound at that order. -/
structure SampleNormHypotheses {Ω n p : Type*} [MeasurableSpace Ω] [Fintype n] [Fintype p]
    (μ : Measure Ω) (x : n × p → Ω → ℝ) (N q φ Casp K D : ℝ) (k : ℕ) : Prop
    extends SampleModel μ x N q φ Casp where
  /-- The fixed norm threshold exceeds 2√Casp. -/
  K_gt : 2 * Real.sqrt Casp < K
  /-- The failure exponent is positive. -/
  D_pos : 0 < D
  /-- The moment order is even. -/
  k_even : Even k
  /-- The moment order is at least `orderConstant K Casp D * log N`. -/
  k_order : orderConstant K Casp D * Real.log N ≤ k
  /-- The normalization parameter satisfies `N ≥ 2Casp`. -/
  N_ge : 2 * Casp ≤ N
  /-- The moment order and decay satisfy `k³ N^{-φ} ≤ 1/2`. -/
  cube_small : (k : ℝ) ^ 3 * N ^ (-φ) ≤ 1 / 2
  /-- The ordered-walk count bound of Erdős, Knowles, Yau and Yin (2013) at order k; it is proved for
  every k by `WalkCount.walk_count`. -/
  walk_count : ∀ v, 1 ≤ v → 2 * (v - 1) ≤ k →
    (walkSet k v).card ≤ k.choose (2 * v - 2) * v ^ (2 * (k - 2 * (v - 1))) * 2 ^ (2 * v - 2)

/-! ### The tail arithmetic -/

/-- If `k ≥ orderConstant K Casp D * log N`, `N₀ ≤ Casp N`, `N ≥ 2Casp`,
`Casp ≥ 1`, `K > 2√Casp` and `D > 0`, then `2N₀(2√Casp)^k ≤ N^{-D} K^k`. -/
theorem tail_arithmetic {N N₀ Casp K D : ℝ} {k : ℕ} (hCasp : 1 ≤ Casp)
    (hK : 2 * Real.sqrt Casp < K) (hD : 0 < D)
    (hN₀le : N₀ ≤ Casp * N) (hN : 2 * Casp ≤ N)
    (hk : orderConstant K Casp D * Real.log N ≤ k) :
    2 * (N₀ * (2 * Real.sqrt Casp) ^ k) ≤ N ^ (-D) * K ^ k := by
  have hs : 0 < Real.sqrt Casp := Real.sqrt_pos.mpr (by linarith)
  have hNpos : 0 < N := by linarith
  have hKpos : 0 < K := by linarith
  set L := Real.log (K / (2 * Real.sqrt Casp)) with hLdef
  have hL : 0 < L := log_ratio_pos hCasp hK
  set ρ := 2 * Real.sqrt Casp / K with hρdef
  have hρpos : 0 < ρ := by positivity
  have hlogρ : Real.log ρ = -L := by
    rw [hρdef, hLdef, ← Real.log_inv, inv_div]
  -- `ρ^k ≤ N^(-(D+2))`
  have hkL : (D + 2) * Real.log N ≤ (k : ℝ) * L := by
    have h1 : orderConstant K Casp D * Real.log N * L ≤ (k : ℝ) * L :=
      mul_le_mul_of_nonneg_right hk hL.le
    have h2 : orderConstant K Casp D * Real.log N * L = (D + 2) * Real.log N := by
      unfold orderConstant
      rw [← hLdef]
      field_simp
    linarith
  have hρk : ρ ^ k ≤ N ^ (-(D + 2)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hρpos, Real.rpow_def_of_pos hNpos, hlogρ]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hsplit : (2 * Real.sqrt Casp) ^ k = ρ ^ k * K ^ k := by
    rw [← mul_pow, hρdef, div_mul_cancel₀ _ hKpos.ne']
  have hpow : N ^ (-D) = N ^ (-(D + 2)) * N ^ 2 := by
    rw [← Real.rpow_natCast N 2, ← Real.rpow_add hNpos]
    congr 1
    push_cast
    ring
  have hNm : 0 ≤ N ^ (-(D + 2)) := Real.rpow_nonneg hNpos.le _
  have hmain : 2 * (N₀ * ρ ^ k) ≤ N ^ (-D) := by
    rw [hpow]
    calc 2 * (N₀ * ρ ^ k) ≤ 2 * (Casp * N * N ^ (-(D + 2))) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul hN₀le hρk (pow_nonneg hρpos.le _) (by positivity)
      _ = (2 * Casp) * N * N ^ (-(D + 2)) := by ring
      _ ≤ N * N * N ^ (-(D + 2)) := by
          apply mul_le_mul_of_nonneg_right _ hNm
          exact mul_le_mul_of_nonneg_right hN hNpos.le
      _ = N ^ (-(D + 2)) * N ^ 2 := by ring
  rw [hsplit]
  have hKk : 0 ≤ K ^ k := pow_nonneg hKpos.le _
  calc 2 * (N₀ * (ρ ^ k * K ^ k)) = 2 * (N₀ * ρ ^ k) * K ^ k := by ring
    _ ≤ N ^ (-D) * K ^ k := mul_le_mul_of_nonneg_right hmain hKk

/-! ### Moment and tail bounds -/

variable {Ω n p : Type*} [MeasurableSpace Ω] [Fintype n] [Fintype p]
  [DecidableEq n] [DecidableEq p]

/-- The sample assumptions give support moment bounds, `k³q ≤ 1/2`, an even trace
moment bound and `P(‖X‖ > K) ≤ N^{-D}`. Whenever `‖X‖ ≤ K`, every row and column
restriction and every coordinate compression of the dilation also has norm at most K.
The probability of any restriction exceeding K is at most N^{-D}. -/
theorem sample_norm_deterministic (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x : n × p → Ω → ℝ) {N q φ Casp K D : ℝ} {k : ℕ}
    (h : SampleNormHypotheses μ x N q φ Casp K D k) :
    -- support moments
    (0 < q ∧ 1 ≤ N * q ^ 2 ∧
      ∀ e, ∀ r : ℕ, 2 ≤ r → ∫ ω, |x e ω| ^ r ∂μ ≤ (1 / N) * q ^ (r - 2)) ∧
    -- the logarithmic order
    (0 < k ∧ (k : ℝ) ^ 3 * q ≤ 1 / 2) ∧
    -- the trace moment bound
    (0 ≤ (∫ ω, Matrix.trace (dilation (realSample fun e => x e ω) ^ k) ∂μ).re ∧
      ‖∫ ω, Matrix.trace (dilation (realSample fun e => x e ω) ^ k) ∂μ‖
        ≤ 2 * (((Fintype.card p + Fintype.card n : ℕ) : ℝ) * (2 * Real.sqrt Casp) ^ k)) ∧
    -- the tail arithmetic
    2 * (((Fintype.card p + Fintype.card n : ℕ) : ℝ) * (2 * Real.sqrt Casp) ^ k)
      ≤ N ^ (-D) * K ^ k ∧
    -- the norm tail
    μ.real {ω | K < ‖realSample fun e => x e ω‖} ≤ N ^ (-D) ∧
    -- simultaneous deletion bounds
    (∀ ω, ‖realSample (fun e => x e ω)‖ ≤ K →
      (∀ (s : Finset n) (t : Finset p),
        ‖(realSample fun e => x e ω).submatrix ((↑) : s → n) ((↑) : t → p)‖ ≤ K) ∧
      ∀ S : Finset (p ⊕ n),
        ‖Deletion.coordProj S * dilation (realSample fun e => x e ω)
          * Deletion.coordProj S‖ ≤ K) ∧
    μ.real {ω | ∃ (s : Finset n) (t : Finset p),
        K < ‖(realSample fun e => x e ω).submatrix ((↑) : s → n) ((↑) : t → p)‖}
      ≤ N ^ (-D) := by
  obtain ⟨e₀⟩ := h.nonempty
  have hCasp := h.asp_one
  have hNpos : 0 < N := by linarith [h.N_ge]
  have hN1 : 1 < N := by linarith [h.N_ge]
  -- support moments
  have hNq : 1 ≤ N * q ^ 2 :=
    SupportMoments.one_le_mul_sq μ (x e₀) (h.meas e₀).aestronglyMeasurable q N hNpos
      (h.bdd e₀) (h.var e₀)
  have hq0 : 0 ≤ q := AnisotropicLocalLaws.cutoff_nonneg μ (x e₀) q (h.bdd e₀)
  have hqpos : 0 < q := by
    rcases hq0.lt_or_eq with hlt | heq
    · exact hlt
    · rw [← heq] at hNq
      norm_num at hNq
  have hmom : ∀ e, ∀ r : ℕ, 2 ≤ r → ∫ ω, |x e ω| ^ r ∂μ ≤ (1 / N) * q ^ (r - 2) :=
    fun e r hr => SupportMoments.abs_moment_le μ (x e) (h.meas e).aestronglyMeasurable q N
      (h.bdd e) r hr (h.var e)
  -- the order
  have hC := orderConstant_pos hCasp h.K_gt h.D_pos
  have hlogN : 0 < Real.log N := Real.log_pos hN1
  have hkpos : 0 < k := by
    have h1 : (0 : ℝ) < k := lt_of_lt_of_le (mul_pos hC hlogN) h.k_order
    exact_mod_cast h1
  have hcube : (k : ℝ) ^ 3 * q ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left h.q_small (by positivity)).trans h.cube_small
  obtain ⟨m, hkm⟩ := h.k_even.two_dvd
  have hm1 : 1 ≤ m := by omega
  -- the trace moment
  have htrace := trace_moment_le x h.indep h.meas h.cent hkm hNpos hqpos hNq h.bdd
    (fun e => (h.var e).le) h.asp hCasp h.walk_count hcube
  have hre0 : 0 ≤ (∫ ω, Matrix.trace (dilation (realSample fun e => x e ω) ^ k) ∂μ).re := by
    rw [hkm]
    exact WalkTraceExpectation.integral_trace_dilation_even_pow_re_nonneg x m
  -- the arithmetic
  have hN₀le : ((Fintype.card p + Fintype.card n : ℕ) : ℝ) ≤ Casp * N :=
    (div_le_iff₀ hNpos).mp h.asp
  have harith := tail_arithmetic hCasp h.K_gt h.D_pos hN₀le h.N_ge h.k_order
  -- the norm tail
  have hKpos : 0 < K := by
    have : 0 ≤ Real.sqrt Casp := Real.sqrt_nonneg _
    linarith [h.K_gt]
  have hint : Integrable (fun ω =>
      (Matrix.trace (dilation (realSample fun e => x e ω) ^ (2 * m))).re) μ := by
    have := (WalkTraceExpectation.integrable_trace_pow x h.meas q h.bdd (2 * m)).re
    simpa using this
  have hbudget : ∫ ω, (Matrix.trace (dilation (realSample fun e => x e ω) ^ (2 * m))).re ∂μ
      ≤ N ^ (-D) * K ^ (2 * m) := by
    have hre : ∫ ω, (Matrix.trace (dilation (realSample fun e => x e ω) ^ (2 * m))).re ∂μ
        = (∫ ω, Matrix.trace (dilation (realSample fun e => x e ω) ^ (2 * m)) ∂μ).re := by
      have := integral_re (WalkTraceExpectation.integrable_trace_pow x h.meas q h.bdd (2 * m))
      simpa using this
    rw [hre, ← hkm]
    exact (Complex.re_le_norm _).trans (htrace.trans harith)
  have htail : μ.real {ω | K < ‖realSample fun e => x e ω‖} ≤ N ^ (-D) :=
    NormTail.sample_norm_fixed_threshold_tail K hKpos (fun ω => realSample fun e => x e ω)
      (fun _ => m) (fun _ => N ^ (-D)) (fun _ => hm1) (fun _ => hint) (fun _ => hbudget) D
  -- deletion bounds
  have hdel : ∀ ω, ‖realSample (fun e => x e ω)‖ ≤ K →
      (∀ (s : Finset n) (t : Finset p),
        ‖(realSample fun e => x e ω).submatrix ((↑) : s → n) ((↑) : t → p)‖ ≤ K) ∧
      ∀ S : Finset (p ⊕ n),
        ‖Deletion.coordProj S * dilation (realSample fun e => x e ω)
          * Deletion.coordProj S‖ ≤ K := by
    intro ω hω
    refine ⟨fun s t => ?_, fun S => ?_⟩
    · exact (submatrix_norm_le _ _ _ Subtype.val_injective Subtype.val_injective).trans hω
    · refine Deletion.norm_deletion_le_of_le ?_ S
      rw [dilation_norm]
      exact hω
  have hsub : {ω | ∃ (s : Finset n) (t : Finset p),
        K < ‖(realSample fun e => x e ω).submatrix ((↑) : s → n) ((↑) : t → p)‖}
      ⊆ {ω | K < ‖realSample fun e => x e ω‖} := by
    rintro ω ⟨s, t, hst⟩
    exact lt_of_lt_of_le hst
      (submatrix_norm_le _ _ _ Subtype.val_injective Subtype.val_injective)
  refine ⟨⟨hqpos, hNq, hmom⟩, ⟨hkpos, hcube⟩, ⟨hre0, htrace⟩, harith, htail, hdel, ?_⟩
  exact (measureReal_mono hsub (measure_ne_top μ _)).trans htail

/-! ### The asymptotic form -/

/-- For fixed `K > 2√Casp` and `D > 0`, all sufficiently large models satisfying
SampleModel and the ordered-walk bound at the chosen logarithmic order satisfy
`P(‖X‖ > K) ≤ N^{-D}`. -/
theorem sample_norm_tail_eventually {φ Casp K D : ℝ} (hφ : 0 < φ) (hCasp : 1 ≤ Casp)
    (hK : 2 * Real.sqrt Casp < K) (hD : 0 < D) :
    ∀ᶠ N : ℕ in atTop, ∀ (Ω n p : Type) [MeasurableSpace Ω] [Fintype n] [Fintype p]
      [DecidableEq n] [DecidableEq p] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (x : n × p → Ω → ℝ) (q : ℝ),
      SampleModel μ x N q φ Casp →
      WalkCountBound
        (LogOrderChain.chosenOrder (orderConstant K Casp D) (orderConstant_pos hCasp hK hD) N) →
      μ.real {ω | K < ‖realSample fun e => x e ω‖} ≤ (N : ℝ) ^ (-D) := by
  set C := orderConstant K Casp D with hCdef
  have hC : 0 < C := orderConstant_pos hCasp hK hD
  have hk : ∀ᶠ N in atTop,
      (LogOrderChain.chosenOrder C hC N : ℝ) ≤ C * Real.log N + 2 := by
    filter_upwards [eventually_gt_atTop 1] with N hN using
      (LogOrderChain.chosenOrder_spec hC hN).2.2.2
  have hcube := LogOrderAsymptotics.eventually_cube_mul_le_half (q := fun N : ℕ => (N : ℝ) ^ (-φ))
    hφ hk (Eventually.of_forall fun N => Real.rpow_nonneg (Nat.cast_nonneg N) _)
    (Eventually.of_forall fun N => le_rfl)
  have hlarge : ∀ᶠ N : ℕ in atTop, 2 * Casp ≤ (N : ℝ) := by
    obtain ⟨M, hM⟩ := exists_nat_ge (2 * Casp)
    filter_upwards [eventually_ge_atTop M] with N hN
    exact hM.trans (by exact_mod_cast hN)
  filter_upwards [eventually_gt_atTop 1, hcube, hlarge] with N hN1 hcN hlN
  intro Ω n p _ _ _ _ _ μ _ x q hmod hcount
  obtain ⟨heven, -, hlo, -⟩ := LogOrderChain.chosenOrder_spec hC hN1
  have hbundle : SampleNormHypotheses μ x N q φ Casp K D (LogOrderChain.chosenOrder C hC N) :=
    { toSampleModel := hmod
      K_gt := hK
      D_pos := hD
      k_even := heven
      k_order := hlo
      N_ge := hlN
      cube_small := hcN.2
      walk_count := hcount }
  exact (sample_norm_deterministic μ x hbundle).2.2.2.2.1



end AnisotropicLocalLaws.NormBound
