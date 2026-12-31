import AnisotropicLocalLaws.Comparison.FifthDerivativeBound
import AnisotropicLocalLaws.Comparison.TestFunctions
import AnisotropicLocalLaws.Comparison.UniformEntries
import AnisotropicLocalLaws.Truncation.AveragedTransfer

/-! # One-entry comparison at a fixed dimension

`cmpStep_integrable` proves integrability of the two resolvent moment observables.
`cmpStep_fixed_S` and `cmpStep_fixed_Y` control their expectations after one replacement.
The errors use the fifth derivative bounds and the probability of large resolvent entries.
-/


open MeasureTheory ProbabilityTheory Finset
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

theorem cmpStep_pow_three {x y w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 ≤ w) (k : ℕ) :
    (x + y + w) ^ k ≤ 3 ^ k * (x ^ k + y ^ k + w ^ k) := by
  have h : ∀ v : ℝ, 0 ≤ v → x ≤ v → y ≤ v → w ≤ v → v ^ k ≤ x ^ k + y ^ k + w ^ k →
      (x + y + w) ^ k ≤ 3 ^ k * (x ^ k + y ^ k + w ^ k) := fun v hv h1 h2 h3 h4 =>
    calc (x + y + w) ^ k ≤ (3 * v) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
      _ = 3 ^ k * v ^ k := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)
  have px := pow_nonneg hx k
  have py := pow_nonneg hy k
  have pw := pow_nonneg hw k
  rcases le_total x y with h1 | h1 <;> rcases le_total y w with h2 | h2 <;>
    rcases le_total x w with h3 | h3
  · exact h w hw h3 h2 le_rfl (by linarith)
  · exact h w hw (h1.trans h2) h2 le_rfl (by linarith)
  · exact h y hy h1 le_rfl h2 (by linarith)
  · exact h y hy h1 le_rfl h2 (by linarith)
  · exact h w hw h3 h2 le_rfl (by linarith)
  · exact h x hx le_rfl h1 h3 (by linarith)
  · exact h x hx le_rfl h1 (h2.trans h1) (by linarith)
  · exact h x hx le_rfl h1 h3 (by linarith)

section Fix
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The integral of `c₁ (x + y + w)^k + c₂ 1_G`. -/
theorem cmpStep_int {x y w : Ω → ℝ} (mx : Measurable x) (my : Measurable y) (mw : Measurable w)
    (hx : ∀ ω, 0 ≤ x ω) (hy : ∀ ω, 0 ≤ y ω) (hw : ∀ ω, 0 ≤ w ω) (k : ℕ)
    (ix : Integrable (fun ω => x ω ^ k) P) (iy : Integrable (fun ω => y ω ^ k) P)
    (iw : Integrable (fun ω => w ω ^ k) P) {G : Set Ω} (hG : MeasurableSet G) {c₁ : ℝ}
    (h1 : 0 ≤ c₁) (c₂ : ℝ) :
    Integrable (fun ω => c₁ * (x ω + y ω + w ω) ^ k + G.indicator (fun _ => c₂) ω) P ∧
    ∫ ω, (c₁ * (x ω + y ω + w ω) ^ k + G.indicator (fun _ => c₂) ω) ∂P ≤
      c₁ * (3 ^ k * ((∫ ω, x ω ^ k ∂P) + (∫ ω, y ω ^ k ∂P) + ∫ ω, w ω ^ k ∂P)) +
        c₂ * P.real G := by
  have ixy : Integrable (fun ω => x ω ^ k + y ω ^ k) P := ix.add iy
  have ib : Integrable (fun ω => 3 ^ k * (x ω ^ k + y ω ^ k + w ω ^ k)) P :=
    (ixy.add iw).const_mul _
  have is : Integrable (fun ω => (x ω + y ω + w ω) ^ k) P :=
    ib.mono' (((mx.add my).add mw).pow_const k).aestronglyMeasurable (.of_forall fun ω => by
      rw [Real.norm_of_nonneg (pow_nonneg (add_nonneg (add_nonneg (hx ω) (hy ω)) (hw ω)) k)]
      exact cmpStep_pow_three (hx ω) (hy ω) (hw ω) k)
  have iG : Integrable (G.indicator fun _ => c₂) P := (integrable_const c₂).indicator hG
  refine ⟨(is.const_mul c₁).add iG, ?_⟩
  rw [integral_add (is.const_mul c₁) iG, integral_const_mul, integral_indicator_const c₂ hG,
    smul_eq_mul, mul_comm (P.real G)]
  refine add_le_add_left (mul_le_mul_of_nonneg_left ?_ h1) _
  calc ∫ ω, (x ω + y ω + w ω) ^ k ∂P
      ≤ ∫ ω, 3 ^ k * (x ω ^ k + y ω ^ k + w ω ^ k) ∂P :=
        integral_mono is ib fun ω => cmpStep_pow_three (hx ω) (hy ω) (hw ω) k
    _ = _ := by
        rw [integral_const_mul, integral_add ixy iw, integral_add ix iy]

variable {n q : ℕ} {B : Matrix (Fin q) (Fin q) ℝ} {A : Matrix (Fin n) (Fin n) ℝ} {z : ℂ}
  (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) {K : ℝ} (hK : 1 ≤ K)
  (hN : (1 : ℝ) ≤ n) (hη : (n : ℝ)⁻¹ ≤ z.im)
  (hAK : ‖A.map Complex.ofReal‖ ≤ K) (hp : (q : ℝ) ≤ K * n)
  {Z : Ω → Matrix (Fin n) (Fin q) ℝ} (hZm : ∀ a b, Measurable fun ω => Z ω a b)
  (hZ : ∀ ω a b, |Z ω a b| ≤ 1) (s : Fin n × Fin q)

include hB hA hz hZm in
theorem cmpStep_meas_s (a : Idx (Fin q) (Fin n)) :
    Measurable fun ω => (Jmat B A z (Z ω) a a).im / ((n : ℝ) * z.im) :=
  (Complex.measurable_im.comp (measurable_Jmat_entry hB hA hz hZm a a)).div_const _

include hB hA hz in
theorem cmpStep_s_nonneg (M : Matrix (Fin n) (Fin q) ℝ) (a : Idx (Fin q) (Fin n)) :
    0 ≤ (Jmat B A z M a a).im / ((n : ℝ) * z.im) :=
  div_nonneg (cmpLine_im_nonneg hB hA hz M a) (mul_nonneg (Nat.cast_nonneg n) hz.le)

include hB hA hz hK hN hη hAK hp hZm hZ s in
/-- The powers of `s_a` and of `|m_n - m|` are integrable. -/
theorem cmpStep_integrable (l : ℕ) :
    (∀ a, Integrable (fun ω => ((Jmat B A z (Z ω) a a).im / ((n : ℝ) * z.im)) ^ (2 * l)) P) ∧
    Integrable (fun ω => ‖mn B A z (Z ω) - mdet B A z‖ ^ (2 * l)) P := by
  have : Nonempty (Fin n) := ⟨s.1⟩
  have : Nonempty (Fin q) := ⟨s.2⟩
  have h := fun ω => cmpFifth_crude_fun hB hA hz hK (by simpa using hN) (by simpa using hη) hAK
    (by simpa using hp) (Z ω) (hZ ω) l
  simp only [Fintype.card_fin] at h
  exact ⟨fun a => Integrable.of_bound
    ((cmpStep_meas_s hB hA hz hZm a).pow_const _).aestronglyMeasurable _
    (.of_forall fun ω => (h ω).1 a), Integrable.of_bound
    ((((measurable_mn hB hA hz hZm).sub_const _).norm.pow_const _).aestronglyMeasurable) _
    (.of_forall fun ω => (h ω).2)⟩

variable {ξ' : Ω → ℝ} (hξ' : Measurable ξ')
  (hi : IndepFun (fun ω => dropE (Z ω) s) (fun ω => Z ω s.1 s.2) P)
  (hi' : IndepFun (fun ω => dropE (Z ω) s) ξ' P) {χ β C : ℝ} (hβ : 1 ≤ β) (hχ : 8 * χ * β ≤ 1)
  (hb : ∀ ω, |Z ω s.1 s.2| ≤ χ) (hb' : ∀ᵐ ω ∂P, |ξ' ω| ≤ χ) (hχ1 : χ ≤ 1)
  (hmom : ∀ k ∈ Icc 1 4, ∫ ω, Z ω s.1 s.2 ^ k ∂P = ∫ ω, ξ' ω ^ k ∂P)
  (hC : ∫ ω, Z ω s.1 s.2 ^ 4 ∂P ≤ C) (l : ℕ)

include hB hA hz hK hN hη hAK hp hZm hZ hξ' hi hi' hβ hχ hb hb' hχ1 hmom hC

/-- **One replacement, `E s_a^(2l)`**, at a fixed size. -/
theorem cmpStep_fixed_S (a : Idx (Fin q) (Fin n)) :
    |(∫ ω, ((Jmat B A z (Z ω) a a).im / ((n : ℝ) * z.im)) ^ (2 * l) ∂P) -
      ∫ ω, ((Jmat B A z (replaceRealEntry (Z ω) s.1 s.2 (ξ' ω)) a a).im /
        ((n : ℝ) * z.im)) ^ (2 * l) ∂P| ≤
      χ * C / 60 * (cFifthS l * β ^ 5 * (3 ^ (2 * l) *
        ((∫ ω, ((Jmat B A z (Z ω) a a).im / ((n : ℝ) * z.im)) ^ (2 * l) ∂P) +
        (∫ ω, ((Jmat B A z (Z ω) (lab1 s.2) (lab1 s.2)).im / ((n : ℝ) * z.im)) ^ (2 * l) ∂P) +
        ∫ ω, ((Jmat B A z (Z ω) (lab2 s.1) (lab2 s.1)).im / ((n : ℝ) * z.im)) ^ (2 * l) ∂P)) +
        cCrude K l * (n : ℝ) ^ (10 * l + 25) *
          P.real {ω | ∃ x y, β < ‖Jmat B A z (Z ω) x y‖}) := by
  have hχ0 : 0 ≤ χ := by
    obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure P
    exact (abs_nonneg _).trans (hb ω)
  have hC0 : 0 ≤ C := le_trans (integral_nonneg fun ω => (by decide : Even 4).pow_nonneg _) hC
  have hi1 := (cmpStep_integrable (P := P) hB hA hz hK hN hη hAK hp hZm hZ s l).1
  obtain ⟨iM, hM⟩ := cmpStep_int (cmpStep_meas_s hB hA hz hZm a)
    (cmpStep_meas_s hB hA hz hZm (lab1 s.2)) (cmpStep_meas_s hB hA hz hZm (lab2 s.1))
    (fun ω => cmpStep_s_nonneg hB hA hz (Z ω) a) (fun ω => cmpStep_s_nonneg hB hA hz (Z ω) _)
    (fun ω => cmpStep_s_nonneg hB hA hz (Z ω) _) (2 * l) (hi1 _) (hi1 _) (hi1 _)
    (measurableSet_exists_Jmat_gt hB hA hz hZm β)
    (mul_nonneg (cFifthS_nonneg l) (by positivity : (0 : ℝ) ≤ β ^ 5))
    (cCrude K l * (n : ℝ) ^ (10 * l + 25))
  refine (line_taylor4_fourth hZm s hξ' hi hi' (.of_forall hb) hb' hmom hC
    (imJ_pow_contDiff5 hB hA hz a _ _) (integrable_const _)
    (.of_forall fun ω t ht => by
      simpa using (cmpFifth_crude hB hA hz hK (by simpa using hN) (by simpa using hη) hAK
        (by simpa using hp) (Z ω) (hZ ω) s l (k := 0) (by omega) t (ht.trans hχ1)).1 a) iM
    (.of_forall fun ω t ht => ?_)).trans (mul_le_mul_of_nonneg_left hM (by positivity))
  have h := cmpFifth_s_all hB hA hz hK (by simpa using hN) (by simpa using hη) hAK
    (by simpa using hp) (Z ω) (hZ ω) s hβ hχ (hb ω) a l t ht
  simp only [Fintype.card_fin] at h
  refine h.trans (le_of_eq (congrArg _ ?_))
  by_cases hg : ∀ x y, ‖Jmat B A z (Z ω) x y‖ ≤ β
  · rw [ite_eq_left hg, Set.indicator_of_notMem]
    rintro ⟨x, y, hxy⟩
    exact absurd (hg x y) (not_le.mpr hxy)
  · rw [ite_eq_right hg, Set.indicator_of_mem]
    push Not at hg
    exact hg

/-- **One replacement, `E |m_n - m|^(2l)`**, at a fixed size. -/
theorem cmpStep_fixed_Y :
    |(∫ ω, ‖mn B A z (Z ω) - mdet B A z‖ ^ (2 * l) ∂P) -
      ∫ ω, ‖mn B A z (replaceRealEntry (Z ω) s.1 s.2 (ξ' ω)) - mdet B A z‖ ^ (2 * l) ∂P| ≤
      χ * C / 60 * (cFifthY l * β ^ 5 * (3 ^ (2 * l) *
        ((∫ ω, ‖mn B A z (Z ω) - mdet B A z‖ ^ (2 * l) ∂P) +
        (∫ ω, ((Jmat B A z (Z ω) (lab1 s.2) (lab1 s.2)).im / ((n : ℝ) * z.im)) ^ (2 * l) ∂P) +
        ∫ ω, ((Jmat B A z (Z ω) (lab2 s.1) (lab2 s.1)).im / ((n : ℝ) * z.im)) ^ (2 * l) ∂P)) +
        cCrude K l * (n : ℝ) ^ (10 * l + 25) *
          P.real {ω | ∃ x y, β < ‖Jmat B A z (Z ω) x y‖}) := by
  have hχ0 : 0 ≤ χ := by
    obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure P
    exact (abs_nonneg _).trans (hb ω)
  have hC0 : 0 ≤ C := le_trans (integral_nonneg fun ω => (by decide : Even 4).pow_nonneg _) hC
  have hi1 := cmpStep_integrable (P := P) hB hA hz hK hN hη hAK hp hZm hZ s l
  obtain ⟨iM, hM⟩ := cmpStep_int ((measurable_mn hB hA hz hZm).sub_const (mdet B A z)).norm
    (cmpStep_meas_s hB hA hz hZm (lab1 s.2)) (cmpStep_meas_s hB hA hz hZm (lab2 s.1))
    (fun ω => norm_nonneg _) (fun ω => cmpStep_s_nonneg hB hA hz (Z ω) _)
    (fun ω => cmpStep_s_nonneg hB hA hz (Z ω) _) (2 * l) hi1.2 (hi1.1 _) (hi1.1 _)
    (measurableSet_exists_Jmat_gt hB hA hz hZm β)
    (mul_nonneg (cFifthY_nonneg l) (by positivity : (0 : ℝ) ≤ β ^ 5))
    (cCrude K l * (n : ℝ) ^ (10 * l + 25))
  refine (line_taylor4_fourth hZm s hξ' hi hi' (.of_forall hb) hb' hmom hC
    (mn_sub_pow_contDiff5 hB hA hz _ _) (integrable_const _)
    (.of_forall fun ω t ht => by
      simpa using (cmpFifth_crude hB hA hz hK (by simpa using hN) (by simpa using hη) hAK
        (by simpa using hp) (Z ω) (hZ ω) s l (k := 0) (by omega) t (ht.trans hχ1)).2) iM
    (.of_forall fun ω t ht => ?_)).trans (mul_le_mul_of_nonneg_left hM (by positivity))
  have h := cmpFifth_Y_all hB hA hz hK (by simpa using hN) (by simpa using hη) hAK
    (by simpa using hp) (Z ω) (hZ ω) s hβ hχ (hb ω) l t ht
  simp only [Fintype.card_fin] at h
  refine h.trans (le_of_eq (congrArg _ ?_))
  by_cases hg : ∀ x y, ‖Jmat B A z (Z ω) x y‖ ≤ β
  · rw [ite_eq_left hg, Set.indicator_of_notMem]
    rintro ⟨x, y, hxy⟩
    exact absurd (hg x y) (not_le.mpr hxy)
  · rw [ite_eq_right hg, Set.indicator_of_mem]
    push Not at hg
    exact hg

end Fix

end AnisotropicLocalLaws
