import AnisotropicLocalLaws.Examples.NoAtom
import AnisotropicLocalLaws.LocalLaw.EventualRegularity

/-! # Model classes and rectangular sign examples

`ModelAt.relax` preserves the standing assumptions when their constants are relaxed.
`RegBulk.mono_const` lowers the positive bulk regularity function.
`colModel` gives normalized independent signs with any number of columns.
`colModel_half_extreme` identifies the non-atomic extreme support points for the
choice of approximately half as many columns as rows.
-/

open MeasureTheory Filter Set ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator BigOperators ENNReal

universe u

namespace AnisotropicLocalLaws

/-! ### Monotonicity in the constants -/

/-- At positive size the standing assumptions persist when τ₀ and the tail exponent
decrease and the fourth moment constant increases, with the same tail thresholds. -/
theorem ModelAt.relax {n : ℕ} {M : RowModel.{u} n} {τ₀ τ₁ C4 C4' cχ cχ' : ℝ} {r : ℝ → ℝ → ℕ}
    (H : ModelAt M τ₀ C4 cχ r) (hn : 1 ≤ n) (h1 : 0 < τ₁) (h2 : τ₁ ≤ τ₀) (h3 : C4 ≤ C4')
    (h4 : cχ' ≤ cχ) : ModelAt M τ₁ C4' cχ' r := by
  have hi : τ₀⁻¹ ≤ τ₁⁻¹ := inv_anti₀ h1 h2
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact
    { symm_B := H.symm_B
      symm_A := H.symm_A
      meas := H.meas
      int4 := H.int4
      mean := H.mean
      var := H.var
      fourth := fun a b => (H.fourth a b).trans (div_le_div_of_nonneg_right h3 (sq_nonneg _))
      indep := H.indep
      ident := H.ident
      norm_A_low := fun h => h2.trans (H.norm_A_low h)
      norm_A := H.norm_A.trans hi
      norm_B := H.norm_B.trans hi
      aspect_low := (mul_le_mul_of_nonneg_right h2 hn0).trans H.aspect_low
      aspect := H.aspect.trans (mul_le_mul_of_nonneg_right hi hn0)
      chi_low := H.chi_low
      chi_high := H.chi_high.trans (Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg h4))
      supp := H.supp }

/-- Bulk regularity persists when its positive regularity function decreases pointwise. -/
theorem RegBulk.mono_const {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
    {B : Matrix p p ℝ} {A : Matrix n n ℝ} {l u τ : ℝ} {c c' : ℝ → ℝ} (H : RegBulk B A l u τ c)
    (hpos : ∀ t, 0 < t → 0 < c' t) (hle : ∀ t, 0 < t → c' t ≤ c t) : RegBulk B A l u τ c' :=
  ⟨H.length, hpos, fun t ht E hE => by
    obtain ⟨h₀, h1, h2⟩ := H.boundary t ht E hE
    exact ⟨h₀, h1, (hle t ht).trans h2⟩⟩

/-! ### Independent signs with `q` columns -/

/-- The model with `n` rows and `q` columns: `A = I`, `B = 0`, independent signs `± n^{-1/2}`,
`χ = n^{-1/2}`. The probability space is in an arbitrary universe. -/
noncomputable def colModel (n q : ℕ) : RowModel.{u} n where
  Ω := Fin n × Fin q → ULift.{u} Bool
  μ := Measure.pi fun _ => coin
  p := q
  B := 0
  A := 1
  Z := fun ω => Matrix.of fun a b => sgn ((n : ℝ) ^ (-(1 / 2 : ℝ))) (ω (a, b))
  χ := (n : ℝ) ^ (-(1 / 2 : ℝ))

/-- The integral of a function of one entry of the sign model: the mean of its two values. -/
theorem colModel_integral (n q : ℕ) (a : Fin n) (b : Fin q) (g : ℝ → ℝ) (hg : Measurable g) :
    ∫ ω, g ((colModel.{u} n q).Z ω a b) ∂(colModel.{u} n q).μ =
      (g ((n : ℝ) ^ (-(1 / 2 : ℝ))) + g (-(n : ℝ) ^ (-(1 / 2 : ℝ)))) / 2 := by
  have h1 : Measurable fun x : ULift.{u} Bool => g (sgn ((n : ℝ) ^ (-(1 / 2 : ℝ))) x) :=
    hg.comp (sgn_measurable _)
  have h := integral_comp_eval (μ := fun _ : Fin n × Fin q => coin.{u}) (i := (a, b))
    h1.aestronglyMeasurable
  refine h.trans ((integral_coin _ h1).trans ?_)
  simp [sgn]

/-- The rectangular sign model satisfies the standing assumptions when its column
number obeys the aspect ratio bounds and the constants satisfy the stated ranges. -/
theorem colModel_modelAt {τ₀ C4 cχ : ℝ} (hτ : 0 < τ₀) (hτ1 : τ₀ ≤ 1) (hC4 : 1 ≤ C4)
    (hc : 0 < cχ) (hc2 : cχ ≤ 1 / 2) (r : ℝ → ℝ → ℕ) {n q : ℕ} (hq1 : τ₀ * n ≤ q)
    (hq2 : (q : ℝ) ≤ τ₀⁻¹ * n) : ModelAt (colModel.{u} n q) τ₀ C4 cχ r := by
  set t : ℝ := (n : ℝ) ^ (-(1 / 2 : ℝ)) with ht
  have ht0 : 0 ≤ t := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hinv : 1 ≤ τ₀⁻¹ := (one_le_inv₀ hτ).mpr hτ1
  have hmeas : ∀ (a : Fin n) (b : Fin q), Measurable fun ω => (colModel.{u} n q).Z ω a b :=
    fun a b => (sgn_measurable t).comp (measurable_pi_apply (a, b))
  have habs : ∀ ω (a : Fin n) (b : Fin q), |(colModel.{u} n q).Z ω a b| = t := fun ω a b =>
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
      ident := fun q₁ q₂ => ?_
      norm_A_low := fun hn => ?_
      norm_A := ?_
      norm_B := ?_
      aspect_low := hq1
      aspect := hq2
      chi_low := le_rfl
      chi_high := ?_
      supp := fun ε hε D hD _ _ => ?_ }
  · refine Integrable.of_bound ((hmeas a b).pow_const 4).aestronglyMeasurable (t ^ 4)
      (Eventually.of_forall fun ω => ?_)
    exact (norm_pow _ 4).trans_le (pow_le_pow_left₀ (norm_nonneg _) (habs ω a b).le 4)
  · refine (colModel_integral n q a b (fun x => x) measurable_id).trans ?_
    ring
  · refine (colModel_integral n q a b (fun x => x ^ 2) (by fun_prop)).trans ?_
    rw [← half_sq n]
    ring
  · refine (colModel_integral n q a b (fun x => x ^ 4) (by fun_prop)).trans_le ?_
    have e : (t ^ 4 + (-t) ^ 4) / 2 = 1 / (n : ℝ) ^ 2 := by rw [← h4]; ring
    refine e.trans_le ?_
    gcongr
  · exact iIndepFun_pi (μ := fun _ : Fin n × Fin q => coin.{u}) (X := fun _ => sgn t)
      fun _ => (sgn_measurable t).aemeasurable
  · refine ⟨(hmeas q₁.1 q₁.2).aemeasurable, (hmeas q₂.1 q₂.2).aemeasurable, ?_⟩
    have e : ∀ q₀ : Fin n × Fin q,
        Measure.map (fun ω => (colModel.{u} n q).Z ω q₀.1 q₀.2) (colModel.{u} n q).μ =
          Measure.map (sgn.{u} t) coin := fun q₀ => by
      have h := (measurePreserving_eval (fun _ : Fin n × Fin q => coin.{u}) q₀).map_eq
      calc _ = Measure.map (sgn.{u} t)
            (Measure.map (Function.eval q₀) (Measure.pi fun _ : Fin n × Fin q => coin.{u})) :=
            (Measure.map_map (sgn_measurable t) (measurable_pi_apply q₀)).symm
        _ = _ := by rw [h]
    exact (e q₁).trans (e q₂).symm
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have e : cx (colModel.{u} n q).A = (1 : Matrix (Fin n) (Fin n) ℂ) :=
      Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one
    rw [e, norm_one]
    exact hτ1
  · have e : cx (colModel.{u} n q).A = (1 : Matrix (Fin n) (Fin n) ℂ) :=
      Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one
    rw [e]
    exact matrix_identity_norm_le_one.trans hinv
  · have e : cx (colModel.{u} n q).B = (0 : Matrix (Fin q) (Fin q) ℂ) :=
      Matrix.map_zero _ Complex.ofReal_zero
    exact ((congrArg norm e).trans norm_zero).trans_le (by linarith)
  · change t ≤ _
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [ht, h, Nat.cast_zero, Real.zero_rpow (by norm_num), Real.zero_rpow (by linarith)]
    · exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h) (by linarith)
  · have hs : {ω : (colModel.{u} n q).Ω | (n : ℝ) ^ ε * (colModel.{u} n q).χ <
        ⨆ q₀ : Fin n × Fin (colModel.{u} n q).p, |(colModel.{u} n q).Z ω q₀.1 q₀.2|} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      refine Real.iSup_le (fun q₀ => ?_) (mul_nonneg (by positivity) ht0)
      refine (habs ω q₀.1 q₀.2).trans_le ?_
      have hn : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.zero_le _).trans_lt q₀.1.isLt
      exact le_mul_of_one_le_left ht0 (Real.one_le_rpow hn hε.le)
    refine (congrArg (colModel.{u} n q).μ.real hs).trans_le ?_
    rw [measureReal_empty]
    positivity

/-! ### The member with `q = 2n` columns -/

/-- With twice as many columns as rows, the sign model satisfies the standing
assumptions at every size for the stated constants and any tail thresholds. -/
theorem colModel_two_modelAt {τ₀ C4 cχ : ℝ} (hτ : 0 < τ₀) (hτ1 : τ₀ ≤ 1 / 2) (hC4 : 1 ≤ C4)
    (hc : 0 < cχ) (hc2 : cχ ≤ 1 / 2) (r : ℝ → ℝ → ℕ) (n : ℕ) :
    ModelAt (colModel.{u} n (2 * n)) τ₀ C4 cχ r := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h2 : 2 ≤ τ₀⁻¹ := by
    have h := inv_anti₀ hτ hτ1
    norm_num at h
    exact h
  have h3 := mul_le_mul_of_nonneg_right hτ1 hn
  have h4 := mul_le_mul_of_nonneg_right h2 hn
  refine colModel_modelAt hτ (by linarith) hC4 hc hc2 r ?_ ?_
  · push_cast
    linarith
  · push_cast
    exact h4

/-- At positive size, all edges of the sign model with twice as many columns as rows
are regular for every parameter at most 1/2. -/
theorem colModel_two_edges {n : ℕ} (hn : 1 ≤ n) {τ : ℝ} (hτ : τ ≤ 1 / 2)
    (e : Bool × Fin (detN (colModel.{u} n (2 * n)).B (colModel.{u} n (2 * n)).A)) :
    ∃ he, IsRegularEdge (colModel.{u} n (2 * n)).B (colModel.{u} n (2 * n)).A τ
      (endPt (detL (colModel.{u} n (2 * n)).B (colModel.{u} n (2 * n)).A)
        (detR (colModel.{u} n (2 * n)).B (colModel.{u} n (2 * n)).A) e) he :=
  noAtom_two_edges hn hτ e

/-- At positive size, every bulk component for twice as many columns as rows is regular
for τ ≤ 5 with regularity function `t ↦ t/2`. -/
theorem colModel_two_bulk {n : ℕ} (hn : 1 ≤ n) {τ : ℝ} (hτ : τ ≤ 5)
    (k : Fin (detN (colModel.{u} n (2 * n)).B (colModel.{u} n (2 * n)).A)) :
    RegBulk (colModel.{u} n (2 * n)).B (colModel.{u} n (2 * n)).A
      (detL (colModel.{u} n (2 * n)).B (colModel.{u} n (2 * n)).A k)
      (detR (colModel.{u} n (2 * n)).B (colModel.{u} n (2 * n)).A k) τ fun t => t / 2 :=
  noAtom_two_bulk hn hτ k

/-! ### The member with `q = ⌈n/2⌉` columns -/

/-- With ⌈n/2⌉ columns, the sign model satisfies the standing assumptions at every
size for the stated constants and any tail thresholds. -/
theorem colModel_half_modelAt {τ₀ C4 cχ : ℝ} (hτ : 0 < τ₀) (hτ1 : τ₀ ≤ 1 / 2) (hC4 : 1 ≤ C4)
    (hc : 0 < cχ) (hc2 : cχ ≤ 1 / 2) (r : ℝ → ℝ → ℕ) (n : ℕ) :
    ModelAt (colModel.{u} n (noAtomP n)) τ₀ C4 cχ r := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h2 : 2 ≤ τ₀⁻¹ := by
    have h := inv_anti₀ hτ hτ1
    norm_num at h
    exact h
  have b1 : (n : ℝ) ≤ 2 * noAtomP n := by exact_mod_cast (noAtomP_bounds n).1
  have b2 : (noAtomP n : ℝ) ≤ 2 * n := by exact_mod_cast (noAtomP_bounds n).2
  have h3 := mul_le_mul_of_nonneg_right hτ1 hn
  have h4 := mul_le_mul_of_nonneg_right h2 hn
  exact colModel_modelAt hτ (by linarith) hC4 hc hc2 r (by linarith) (by linarith)

/-- For n ≥ 2 and q = ⌈n/2⌉, the greatest and least support points are `(1 + √(q/n))²`
and `(1 - √(q/n))²`, and neither is an atom. -/
theorem colModel_half_extreme {n : ℕ} (hn : 2 ≤ n) :
    (IsGreatest (detLaw (colModel.{u} n (noAtomP n)).B (colModel.{u} n (noAtomP n)).A).support
        ((1 + noAtomS n) ^ 2) ∧
      (1 + noAtomS n) ^ 2 ∉ detAtoms (colModel.{u} n (noAtomP n)).B (colModel.{u} n (noAtomP n)).A) ∧
    (IsLeast (detLaw (colModel.{u} n (noAtomP n)).B (colModel.{u} n (noAtomP n)).A).support
        ((1 - noAtomS n) ^ 2) ∧
      (1 - noAtomS n) ^ 2 ∉ detAtoms (colModel.{u} n (noAtomP n)).B (colModel.{u} n (noAtomP n)).A) :=
  ((noAtom_consistent_from_two (τ := 1 / 8) le_rfl).2 n hn).2.2

end AnisotropicLocalLaws
