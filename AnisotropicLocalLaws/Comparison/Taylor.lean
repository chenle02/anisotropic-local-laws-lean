import AnisotropicLocalLaws.Fluctuation.TruncatedEntries

/-! # Four-moment replacement through Taylor expansion

`taylor4_remainder` gives a fifth-order remainder after a fourth-order Taylor polynomial.
`site_taylor4_ae` compares expectations of a function at independent matched entries.
`line_taylor4_fourth` bounds a matrix entry replacement using a fourth moment and entry bound.
-/


open MeasureTheory Filter Finset ProbabilityTheory
open scoped Matrix BigOperators

namespace AnisotropicLocalLaws

/-- The Taylor remainder of order five at `0`, with the constant `1/120`, for `t` of either sign. -/
theorem taylor4_remainder {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : ℝ → F} (hf : ContDiff ℝ 5 f) {t m : ℝ}
    (hm : ∀ s, |s| ≤ |t| → ‖iteratedDeriv 5 f s‖ ≤ m) :
    ‖f t - ∑ k ∈ range 5, ((k.factorial : ℝ)⁻¹ * t ^ k) • iteratedDeriv k f 0‖ ≤
      |t| ^ 5 / 120 * m := by
  rcases eq_or_ne (0 : ℝ) t with rfl | ht
  · simp [sum_range_succ]
  have hu : UniqueDiffOn ℝ (Set.uIcc 0 t) := uniqueDiffOn_uIcc ht
  have h := taylor_integral_remainder (f := f) (x := t) (x₀ := 0) (n := 4)
    (by exact_mod_cast hf.contDiffOn)
  have e : taylorWithinEval f 4 (Set.uIcc 0 t) 0 t =
      ∑ k ∈ range 5, ((k.factorial : ℝ)⁻¹ * t ^ k) • iteratedDeriv k f 0 := by
    rw [taylor_within_apply]
    refine sum_congr rfl fun k hk => ?_
    have hk5 : k ≤ 5 := (mem_range.mp hk).le
    rw [sub_zero, iteratedDerivWithin_eq_iteratedDeriv hu
      ((hf.of_le (by exact_mod_cast hk5)).contDiffAt) Set.left_mem_uIcc]
  rw [e] at h
  rw [h]
  have hg : ∫ s in (0 : ℝ)..t, (t - s) ^ 4 / 24 * m = t ^ 5 / 120 * m := by
    have h4 : ∫ s in (0 : ℝ)..t, (t - s) ^ 4 = t ^ 5 / 5 := by
      rw [intervalIntegral.integral_comp_sub_left (fun s => s ^ 4) t, integral_pow]
      norm_num
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div, h4]
    ring
  have hle := intervalIntegral.norm_integral_le_abs_of_norm_le (μ := volume) (a := 0) (b := t)
    (f := fun s => ((t - s) ^ 4 / (Nat.factorial 4 : ℝ)) •
      iteratedDerivWithin (4 + 1) f (Set.uIcc 0 t) s) (g := fun s => (t - s) ^ 4 / 24 * m)
    ((ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun s hs => by
      have hs' : s ∈ Set.uIcc 0 t := Set.uIoc_subset_uIcc hs
      have hst : |s| ≤ |t| := by simpa using Set.abs_sub_left_of_mem_uIcc hs'
      rw [norm_smul, iteratedDerivWithin_eq_iteratedDeriv hu
        (by exact_mod_cast hf.contDiffAt) hs', Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (by positivity) (Nat.cast_nonneg _))]
      have e24 : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
      rw [e24]
      exact mul_le_mul_of_nonneg_left (hm s hst) (by positivity)))
    (by apply Continuous.intervalIntegrable; fun_prop)
  rw [hg] at hle
  refine hle.trans (le_of_eq ?_)
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm 0 (by simp))
  rw [abs_mul, abs_div, abs_pow, abs_of_nonneg hm0, abs_of_pos (by norm_num : (0 : ℝ) < 120)]

/-- Embedding a real function in the complex numbers preserves the norm of its iterated
derivative at any order for which the function is sufficiently smooth. -/
theorem norm_iteratedDeriv_ofReal {f : ℝ → ℝ} {k : ℕ} (hf : ContDiff ℝ k f) (t : ℝ) :
    ‖iteratedDeriv k (fun s => (f s : ℂ)) t‖ = |iteratedDeriv k f t| := by
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv, ← Real.norm_eq_abs,
    ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact Complex.ofRealLI.norm_iteratedFDeriv_comp_left hf.contDiffAt le_rfl

section Prob
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem integrable_pow_of_ae_bdd {X : Ω → ℝ} (hX : Measurable X) {χ : ℝ}
    (hb : ∀ᵐ ω ∂P, |X ω| ≤ χ) (k : ℕ) : Integrable (fun ω => X ω ^ k) P :=
  Integrable.of_bound (hX.pow_const k).aestronglyMeasurable (χ ^ k) (hb.mono fun ω h => by
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h k)

/-- `E|X|⁵ ≤ χ K` if `|X| ≤ χ` almost surely and `E X⁴ ≤ K`. -/
theorem fifth_abs_le {X : Ω → ℝ} (hX : Measurable X) {χ K : ℝ} (hb : ∀ᵐ ω ∂P, |X ω| ≤ χ)
    (hK : ∫ ω, X ω ^ 4 ∂P ≤ K) : ∫ ω, |X ω| ^ 5 ∂P ≤ χ * K := by
  obtain ⟨ω0, h0⟩ := hb.exists
  have hχ : 0 ≤ χ := (abs_nonneg _).trans h0
  have i5 : Integrable (fun ω => |X ω| ^ 5) P := by
    simpa only [abs_pow] using (integrable_pow_of_ae_bdd hX hb 5).abs
  calc ∫ ω, |X ω| ^ 5 ∂P ≤ ∫ ω, χ * X ω ^ 4 ∂P :=
        integral_mono_ae i5 ((integrable_pow_of_ae_bdd hX hb 4).const_mul χ) (hb.mono fun ω h => by
          have e : |X ω| ^ 5 = |X ω| * X ω ^ 4 := by
            rw [pow_succ', Even.pow_abs (by decide)]
          change |X ω| ^ 5 ≤ χ * X ω ^ 4
          rw [e]
          exact mul_le_mul_of_nonneg_right h (by positivity))
    _ = χ * ∫ ω, X ω ^ 4 ∂P := integral_const_mul _ _
    _ ≤ χ * K := mul_le_mul_of_nonneg_left hK hχ

/-- One variable: the expectation of `f` minus its Taylor polynomial at `0`. -/
theorem taylor4_expect {X : Ω → ℝ} (hX : Measurable X) {χ : ℝ} (hb : ∀ᵐ ω ∂P, |X ω| ≤ χ)
    {f : ℝ → ℂ} (hf : ContDiff ℝ 5 f) {m : ℝ}
    (hm : ∀ t, |t| ≤ χ → ‖iteratedDeriv 5 f t‖ ≤ m) :
    ‖(∫ ω, f (X ω) ∂P) - ∑ k ∈ range 5, ((k.factorial : ℝ)⁻¹ * ∫ ω, X ω ^ k ∂P) •
      iteratedDeriv k f 0‖ ≤ (∫ ω, |X ω| ^ 5 ∂P) / 120 * m := by
  have ik : ∀ k, Integrable (fun ω => ((k.factorial : ℝ)⁻¹ * X ω ^ k) • iteratedDeriv k f 0) P :=
    fun k => ((integrable_pow_of_ae_bdd hX hb k).const_mul _).smul_const _
  have i5 : Integrable (fun ω => |X ω| ^ 5) P := by
    simpa only [abs_pow] using (integrable_pow_of_ae_bdd hX hb 5).abs
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -χ) (b := χ)).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  have i0 : Integrable (fun ω => f (X ω)) P :=
    Integrable.of_bound (hf.continuous.measurable.comp hX).aestronglyMeasurable C
      (hb.mono fun ω h => hC _ (abs_le.mp h))
  have es : ∑ k ∈ range 5, ((k.factorial : ℝ)⁻¹ * ∫ ω, X ω ^ k ∂P) • iteratedDeriv k f 0 =
      ∫ ω, ∑ k ∈ range 5, ((k.factorial : ℝ)⁻¹ * X ω ^ k) • iteratedDeriv k f 0 ∂P := by
    rw [integral_finsetSum _ fun k _ => ik k]
    refine sum_congr rfl fun k _ => ?_
    rw [integral_smul_const, integral_const_mul]
  rw [es, ← integral_sub i0 (integrable_finsetSum _ fun k _ => ik k), ← integral_div,
    ← integral_mul_const]
  exact norm_integral_le_of_norm_le ((i5.div_const _).mul_const _) (hb.mono fun ω h =>
    taylor4_remainder hf fun s hs => hm s (hs.trans h))

/-- One variable: two laws with the same first four moments. -/
theorem four_moment_fixed {X X' : Ω → ℝ} (hX : Measurable X) (hX' : Measurable X') {χ : ℝ}
    (hb : ∀ᵐ ω ∂P, |X ω| ≤ χ) (hb' : ∀ᵐ ω ∂P, |X' ω| ≤ χ)
    (hmom : ∀ k ∈ Icc 1 4, ∫ ω, X ω ^ k ∂P = ∫ ω, X' ω ^ k ∂P)
    {f : ℝ → ℂ} (hf : ContDiff ℝ 5 f) {m : ℝ}
    (hm : ∀ t, |t| ≤ χ → ‖iteratedDeriv 5 f t‖ ≤ m) :
    ‖(∫ ω, f (X ω) ∂P) - ∫ ω, f (X' ω) ∂P‖ ≤
      ((∫ ω, |X ω| ^ 5 ∂P) + ∫ ω, |X' ω| ^ 5 ∂P) / 120 * m := by
  have h1 := taylor4_expect hX hb hf hm
  have h2 := taylor4_expect hX' hb' hf hm
  have e : ∑ k ∈ range 5, ((k.factorial : ℝ)⁻¹ * ∫ ω, X' ω ^ k ∂P) • iteratedDeriv k f 0 =
      ∑ k ∈ range 5, ((k.factorial : ℝ)⁻¹ * ∫ ω, X ω ^ k ∂P) • iteratedDeriv k f 0 := by
    refine sum_congr rfl fun k hk => ?_
    rcases Nat.eq_zero_or_pos k with rfl | h0
    · simp
    · rw [hmom k (mem_Icc.mpr ⟨h0, Nat.le_of_lt_succ (mem_range.mp hk)⟩)]
  rw [e] at h2
  calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _
        (∑ k ∈ range 5, ((k.factorial : ℝ)⁻¹ * ∫ ω, X ω ^ k ∂P) • iteratedDeriv k f 0) _
    _ ≤ _ := add_le_add h1 ((norm_sub_rev _ _).le.trans h2)
    _ = _ := by ring

variable {E : Type*} [MeasurableSpace E]

/-- **One replacement, complex values, almost sure bounds.** `N` and `M` may depend on all of `ω`;
they bound `g(R, t)` and its fifth derivative in `t` for `|t| ≤ χ`. -/
theorem site_taylor4_complex {R : Ω → E} {ξ ξ' : Ω → ℝ} (hR : Measurable R) (hξ : Measurable ξ)
    (hξ' : Measurable ξ') (hi : IndepFun R ξ P) (hi' : IndepFun R ξ' P) {χ : ℝ}
    (hb : ∀ᵐ ω ∂P, |ξ ω| ≤ χ) (hb' : ∀ᵐ ω ∂P, |ξ' ω| ≤ χ)
    (hmom : ∀ k ∈ Icc 1 4, ∫ ω, ξ ω ^ k ∂P = ∫ ω, ξ' ω ^ k ∂P)
    {g : E → ℝ → ℂ} (hg : ∀ᵐ ω ∂P, ContDiff ℝ 5 (g (R ω)))
    (hgm : Measurable fun q : E × ℝ => g q.1 q.2) {N : Ω → ℝ} (hN : Integrable N P)
    (hNb : ∀ᵐ ω ∂P, ∀ t, |t| ≤ χ → ‖g (R ω) t‖ ≤ N ω) {M : Ω → ℝ} (hM : Integrable M P)
    (hMb : ∀ᵐ ω ∂P, ∀ t, |t| ≤ χ → ‖iteratedDeriv 5 (g (R ω)) t‖ ≤ M ω) :
    ‖(∫ ω, g (R ω) (ξ ω) ∂P) - ∫ ω, g (R ω) (ξ' ω) ∂P‖ ≤
      ((∫ ω, |ξ ω| ^ 5 ∂P) + ∫ ω, |ξ' ω| ^ 5 ∂P) / 120 * ∫ ω, M ω ∂P := by
  have key : ∀ {X : Ω → ℝ}, Measurable X → (∀ᵐ ω ∂P, |X ω| ≤ χ) →
      Integrable (fun ω => g (R ω) (X ω)) P := fun hX hbX =>
    hN.mono' (hgm.comp (hR.prodMk hX)).aestronglyMeasurable
      ((hNb.and hbX).mono fun ω h => h.1 _ h.2)
  obtain ⟨j, e⟩ := indep_integral hR hξ hi hgm (key hξ hb)
  obtain ⟨j', e'⟩ := indep_integral hR hξ' hi' hgm (key hξ' hb')
  simp only at j e j' e'
  rw [e, e', ← integral_sub j j', ← integral_const_mul]
  exact norm_integral_le_of_norm_le (hM.const_mul _) ((hg.and hMb).mono fun ω h =>
    four_moment_fixed hξ hξ' hb hb' hmom h.1 h.2)

/-- **One replacement, almost sure bounds.** The real form of `site_taylor4_complex`. -/
theorem site_taylor4_ae {R : Ω → E} {ξ ξ' : Ω → ℝ} (hR : Measurable R) (hξ : Measurable ξ)
    (hξ' : Measurable ξ') (hi : IndepFun R ξ P) (hi' : IndepFun R ξ' P) {χ : ℝ}
    (hb : ∀ᵐ ω ∂P, |ξ ω| ≤ χ) (hb' : ∀ᵐ ω ∂P, |ξ' ω| ≤ χ)
    (hmom : ∀ k ∈ Icc 1 4, ∫ ω, ξ ω ^ k ∂P = ∫ ω, ξ' ω ^ k ∂P)
    {g : E → ℝ → ℝ} (hg : ∀ᵐ ω ∂P, ContDiff ℝ 5 (g (R ω)))
    (hgm : Measurable fun q : E × ℝ => g q.1 q.2) {N : Ω → ℝ} (hN : Integrable N P)
    (hNb : ∀ᵐ ω ∂P, ∀ t, |t| ≤ χ → |g (R ω) t| ≤ N ω) {M : Ω → ℝ} (hM : Integrable M P)
    (hMb : ∀ᵐ ω ∂P, ∀ t, |t| ≤ χ → |iteratedDeriv 5 (g (R ω)) t| ≤ M ω) :
    |(∫ ω, g (R ω) (ξ ω) ∂P) - ∫ ω, g (R ω) (ξ' ω) ∂P| ≤
      ((∫ ω, |ξ ω| ^ 5 ∂P) + ∫ ω, |ξ' ω| ^ 5 ∂P) / 120 * ∫ ω, M ω ∂P := by
  have h := site_taylor4_complex (g := fun r t => (g r t : ℂ)) hR hξ hξ' hi hi' hb hb' hmom
    (hg.mono fun ω h => Complex.ofRealCLM.contDiff.comp h) (Complex.measurable_ofReal.comp hgm) hN
    (hNb.mono fun ω h t ht => by rw [Complex.norm_real]; exact h t ht) hM
    ((hg.and hMb).mono fun ω h t ht => by
      rw [norm_iteratedDeriv_ofReal (k := 5) (by exact_mod_cast h.1)]; exact h.2 t ht)
  have e : ∀ X : Ω → ℝ, ∫ ω, (X ω : ℂ) ∂P = ((∫ ω, X ω ∂P : ℝ) : ℂ) := fun _ => integral_ofReal
  rwa [e, e, ← Complex.ofReal_sub, Complex.norm_real] at h

/-! ### Smooth matrix observables -/

section Matrix
open scoped Matrix.Norms.L2Operator
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]

/-- **One entry of the matrix is replaced.** `H` is a real function of the matrix, five times
continuously differentiable; the entry `s` and `ξ'` are each independent of the other entries, both
are at most `χ` in absolute value almost surely, and `ξ'` matches the first four moments of the
entry `s`. `N` and `M` bound `H` and its fifth derivative along the entry `s`. -/
theorem line_taylor4 {Z : Ω → Matrix n p ℝ} (hZ : ∀ a b, Measurable fun ω => Z ω a b) (s : n × p)
    {ξ' : Ω → ℝ} (hξ' : Measurable ξ')
    (hi : IndepFun (fun ω => dropE (Z ω) s) (fun ω => Z ω s.1 s.2) P)
    (hi' : IndepFun (fun ω => dropE (Z ω) s) ξ' P) {χ : ℝ}
    (hb : ∀ᵐ ω ∂P, |Z ω s.1 s.2| ≤ χ) (hb' : ∀ᵐ ω ∂P, |ξ' ω| ≤ χ)
    (hmom : ∀ k ∈ Icc 1 4, ∫ ω, Z ω s.1 s.2 ^ k ∂P = ∫ ω, ξ' ω ^ k ∂P)
    {H : Matrix n p ℝ → ℝ} (hH : ContDiff ℝ 5 H) {N : Ω → ℝ} (hN : Integrable N P)
    (hNb : ∀ᵐ ω ∂P, ∀ t, |t| ≤ χ → |H (replaceRealEntry (Z ω) s.1 s.2 t)| ≤ N ω)
    {M : Ω → ℝ} (hM : Integrable M P)
    (hMb : ∀ᵐ ω ∂P, ∀ t, |t| ≤ χ →
      |iteratedDeriv 5 (fun r => H (replaceRealEntry (Z ω) s.1 s.2 r)) t| ≤ M ω) :
    |(∫ ω, H (Z ω) ∂P) - ∫ ω, H (replaceRealEntry (Z ω) s.1 s.2 (ξ' ω)) ∂P| ≤
      ((∫ ω, |Z ω s.1 s.2| ^ 5 ∂P) + ∫ ω, |ξ' ω| ^ 5 ∂P) / 120 * ∫ ω, M ω ∂P := by
  have hl : ∀ r : n × p → ℝ, ContDiff ℝ 5 fun t => H (replaceRealEntry (matOf r) s.1 s.2 t) :=
    fun r => hH.comp (by
      change ContDiff ℝ 5 fun t : ℝ =>
        matOf r + (t - matOf r s.1 s.2) • Matrix.single s.1 s.2 (1 : ℝ)
      exact contDiff_const.add ((contDiff_id.sub contDiff_const).smul contDiff_const))
  have h := site_taylor4_ae (R := fun ω => dropE (Z ω) s) (ξ := fun ω => Z ω s.1 s.2)
    (g := fun r t => H (replaceRealEntry (matOf r) s.1 s.2 t)) (dropE_measurable hZ s)
    (hZ s.1 s.2) hξ' hi hi' hb hb' hmom (Eventually.of_forall fun ω => hl _)
    (hH.continuous.comp (replace_matOf_continuous s)).measurable hN
    (by simpa only [replace_dropE] using hNb) hM (by simpa only [replace_dropE] using hMb)
  simpa only [replace_dropE, replaceRealEntry_original] using h

/-- For an entry with fourth moment at most `K` and absolute bound `χ`, the expectation
change is at most `χ*K/60` times the expected fifth derivative bound. -/
theorem line_taylor4_fourth {Z : Ω → Matrix n p ℝ} (hZ : ∀ a b, Measurable fun ω => Z ω a b)
    (s : n × p) {ξ' : Ω → ℝ} (hξ' : Measurable ξ')
    (hi : IndepFun (fun ω => dropE (Z ω) s) (fun ω => Z ω s.1 s.2) P)
    (hi' : IndepFun (fun ω => dropE (Z ω) s) ξ' P) {χ K : ℝ}
    (hb : ∀ᵐ ω ∂P, |Z ω s.1 s.2| ≤ χ) (hb' : ∀ᵐ ω ∂P, |ξ' ω| ≤ χ)
    (hmom : ∀ k ∈ Icc 1 4, ∫ ω, Z ω s.1 s.2 ^ k ∂P = ∫ ω, ξ' ω ^ k ∂P)
    (hK : ∫ ω, Z ω s.1 s.2 ^ 4 ∂P ≤ K)
    {H : Matrix n p ℝ → ℝ} (hH : ContDiff ℝ 5 H) {N : Ω → ℝ} (hN : Integrable N P)
    (hNb : ∀ᵐ ω ∂P, ∀ t, |t| ≤ χ → |H (replaceRealEntry (Z ω) s.1 s.2 t)| ≤ N ω)
    {M : Ω → ℝ} (hM : Integrable M P)
    (hMb : ∀ᵐ ω ∂P, ∀ t, |t| ≤ χ →
      |iteratedDeriv 5 (fun r => H (replaceRealEntry (Z ω) s.1 s.2 r)) t| ≤ M ω) :
    |(∫ ω, H (Z ω) ∂P) - ∫ ω, H (replaceRealEntry (Z ω) s.1 s.2 (ξ' ω)) ∂P| ≤
      χ * K / 60 * ∫ ω, M ω ∂P := by
  have h1 := fifth_abs_le (hZ s.1 s.2) hb hK
  have h2 := fifth_abs_le hξ' hb' ((hmom 4 (by simp)).symm.le.trans hK)
  have hM0 : 0 ≤ ∫ ω, M ω ∂P := integral_nonneg_of_ae ((hb.and hMb).mono fun ω h =>
    (abs_nonneg _).trans (h.2 _ h.1))
  refine (line_taylor4 hZ s hξ' hi hi' hb hb' hmom hH hN hNb hM hMb).trans
    (mul_le_mul_of_nonneg_right ?_ hM0)
  linarith

end Matrix
end Prob

end AnisotropicLocalLaws
