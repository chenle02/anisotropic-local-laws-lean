import AnisotropicLocalLaws.Comparison.InterpolationFamily
import AnisotropicLocalLaws.Comparison.ReplacementFixed

/-! # Uniform expectation bounds for one replacement

`CmpFam.eventually_good` bounds the probability of large resolvent entries uniformly.
`cmpStep_S` controls the change of a normalized diagonal moment after one replacement.
`cmpStep_Y` gives the corresponding bound for an averaged error moment.
-/


open MeasureTheory Filter Finset ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

/-- The constant of `cmpStep_S`. -/
noncomputable def cStepS (C4 K : ℝ) (l : ℕ) : ℝ :=
  C4 / 60 * (3 ^ (2 * l + 1) * cFifthS l + cCrude K l)

/-- The constant of `cmpStep_Y`. -/
noncomputable def cStepY (C4 K : ℝ) (l : ℕ) : ℝ :=
  C4 / 60 * (3 ^ (2 * l + 1) * cFifthY l + cCrude K l)

/-- A scalar inequality combining a moment bound, an exceptional-event probability,
and the fifth-power entry scale into a uniform replacement bound. -/
theorem cmpStep_arith {x C4 N r R cF cC m M δ d : ℝ} {k j : ℕ} (hx : 0 ≤ x) (hC4 : 0 ≤ C4)
    (hr : 1 ≤ r) (hR : r ^ 5 ≤ R) (hcF : 0 ≤ cF) (hcC : 0 ≤ cC) (hm : m ≤ 3 * M)
    (hM : 0 ≤ M) (hd : 0 ≤ d) (hδ : N ^ j * δ ≤ d) :
    x * (C4 / N ^ 2) / 60 * (cF * r ^ 5 * (3 ^ k * m) + cC * N ^ j * δ) ≤
      C4 / 60 * (3 ^ (k + 1) * cF + cC) * R * x * (N ^ 2)⁻¹ * (M + d) := by
  have hR1 : 1 ≤ R := (one_le_pow₀ hr).trans hR
  have h1 : cF * r ^ 5 * (3 ^ k * m) ≤ cF * R * (3 ^ k * (3 * M)) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (by positivity))
      (by positivity)).trans (by gcongr)
  have h2 : cC * N ^ j * δ ≤ cC * R * d := by
    calc cC * N ^ j * δ = cC * (N ^ j * δ) := by ring
      _ ≤ cC * d := mul_le_mul_of_nonneg_left hδ hcC
      _ ≤ cC * R * d := by
          refine mul_le_mul_of_nonneg_right ?_ hd
          exact le_mul_of_one_le_right hcC hR1
  have h3 : cF * R * (3 ^ k * (3 * M)) + cC * R * d ≤ (3 ^ (k + 1) * cF + cC) * R * (M + d) := by
    have e : (3 ^ (k + 1) * cF + cC) * R * (M + d) = cF * R * (3 ^ k * (3 * M)) + cC * R * d +
        (3 ^ (k + 1) * cF * R * d + cC * R * M) := by ring
    have : 0 ≤ 3 ^ (k + 1) * cF * R * d + cC * R * M := by positivity
    linarith
  calc _ ≤ x * (C4 / N ^ 2) / 60 * ((3 ^ (k + 1) * cF + cC) * R * (M + d)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by rw [div_eq_mul_inv C4 (N ^ 2)]; ring

section Step
variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ} {A : ∀ n, Matrix (Fin n) (Fin n) ℝ}
  {W : ∀ n, Finset (Sx p n) → Ω n → Matrix (Fin n) (Fin (p n)) ℝ} {ξ : ∀ n, Sx p n → Ω n → ℝ}
  {g : ℕ → ℂ → ℝ} {N : ℕ} {S : ℕ → Set ℂ} {χ : ℕ → ℝ} {C4 c K : ℝ}

omit [∀ n, IsProbabilityMeasure (μ n)] in
theorem cmpMomS_nonneg (l n : ℕ) (z : ℂ) (a : Ix p n) (T : Finset (Sx p n)) :
    0 ≤ cmpMomS μ B A W l n z a T := integral_nonneg fun _ => (even_two_mul l).pow_nonneg _

omit [∀ n, IsProbabilityMeasure (μ n)] in
theorem cmpMomY_nonneg (l n : ℕ) (z : ℂ) (T : Finset (Sx p n)) :
    0 ≤ cmpMomY μ B A W l n z T := integral_nonneg fun _ => (even_two_mul l).pow_nonneg _

/-- For sufficiently large sizes, the entry bound is small relative to a power of `n`
and the probability of a large resolvent entry decays uniformly in point and replacement set. -/
theorem CmpFam.eventually_good (F : CmpFam μ p W ξ χ C4 c)
    (D : ModelDet p B A (fun n (u : DomLab N S n) => u.1) K)
    (hη : ∀ (n : ℕ) (u : DomLab N S n), (n : ℝ)⁻¹ ≤ u.1.im) (L : BddLaw.{u} p B A g N S)
    {ε D' : ℝ} (hε : 0 < ε) (hD' : 0 < D') (j : ℕ) :
    ∃ ε' : ℝ, ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ n ∧ 1 ≤ (n : ℝ) ^ ε' ∧
      ((n : ℝ) ^ ε') ^ 5 ≤ (n : ℝ) ^ (5 * ε) ∧ 8 * χ n * (n : ℝ) ^ ε' ≤ 1 ∧
      ∀ (u : DomLab N S n) (T : Finset (Sx p n)), (n : ℝ) ^ j * (μ n).real
        {ω | ∃ a b, (n : ℝ) ^ ε' < ‖Jmat (B n) (A n) u.1 (W n T ω) a b‖} ≤ (n : ℝ) ^ (-D') := by
  have hc := (F.entries fun _ => ∅).c_pos
  have h0 := (F.entries fun _ => ∅).χ_nonneg
  have hε' : 0 < min ε (c / 10) := lt_min hε (by positivity)
  refine ⟨min ε (c / 10), ?_⟩
  filter_upwards [F.level, eventually_one_le_natCast,
    level_small_unif hc (min_le_right ε (c / 10)) 4 1,
    unif_entries (Zw := W) D hη F.entries F.level L hε' (by positivity : 0 < D' + j)]
    with n h1 hn h2 h3
  have hn0 : (0 : ℝ) < n := by linarith
  have h5 : (n : ℝ) ^ min ε (c / 10) ≤ (n : ℝ) ^ (5 * min ε (c / 10)) :=
    Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  refine ⟨hn, Real.one_le_rpow hn hε'.le, ?_, ?_, fun u T => ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    refine Real.rpow_le_rpow_of_exponent_le hn ?_
    have := min_le_left ε (c / 10)
    push_cast
    linarith
  · have h4 := h2 (χ n) (h0 n) (by rwa [one_mul])
    have h6 := mul_le_mul_of_nonneg_left h5 (h0 n)
    linarith
  · refine (mul_le_mul_of_nonneg_left (h3 u T) (by positivity)).trans (le_of_eq ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_add hn0]
    congr 1; ring

/-- One replacement changes a normalized diagonal moment by at most
`cStepS C4 K l*n^(5*ε)*χ*n^(-2)` times the sum of the diagonal-moment supremum and `n^(-D)`. -/
theorem cmpStep_S (F : CmpFam μ p W ξ χ C4 c)
    (D : ModelDet p B A (fun n (u : DomLab N S n) => u.1) K)
    (hη : ∀ (n : ℕ) (u : DomLab N S n), (n : ℝ)⁻¹ ≤ u.1.im) (L : BddLaw.{u} p B A g N S)
    (l : ℕ) {ε D' : ℝ} (hε : 0 < ε) (hD' : 0 < D') :
    ∀ᶠ n : ℕ in atTop, ∀ (u : DomLab N S n) (a : Ix p n) (T : Finset (Sx p n)), ∀ q ∉ T,
      |cmpMomS μ B A W l n u.1 a (insert q T) - cmpMomS μ B A W l n u.1 a T| ≤
        cStepS C4 K l * (n : ℝ) ^ (5 * ε) * χ n * ((n : ℝ) ^ 2)⁻¹ *
          (cmpM₂ μ B A W l n u.1 + (n : ℝ) ^ (-D')) := by
  obtain ⟨ε', h⟩ := F.eventually_good D hη L hε hD' (10 * l + 25)
  filter_upwards [h] with n ⟨hn, hr, hR, hχ, hbad⟩ u a T q hq
  have E := F.entries fun m => if e : m = n then e ▸ T else ∅
  have hm := E.meas n
  have hl := E.law n
  simp only [dite_true] at hm hl
  have hM := cmpMomS_le_cmpM₂ μ B A W l n u.1
  have h1 := cmpStep_fixed_S (D.symm_B n) (D.symm_A n) (D.im_z n u) D.one_le hn (hη n u)
    (D.norm_A n) (D.aspect n) hm (fun ω a b => ((hl a b).bdd ω).trans (E.le_one n)) q
    (F.meas_ξ n q) (F.indep_old n T q hq) (F.indep_new n T q hq) hr hχ (hl q.1 q.2).bdd
    (F.bdd_ξ n q) (E.le_one n) (F.moments n T q hq) (hl q.1 q.2).fourth l a
  rw [abs_sub_comm]
  have e : cmpMomS μ B A W l n u.1 a (insert q T) = ∫ ω, ((Jmat (B n) (A n) u.1
      (replaceRealEntry (W n T ω) q.1 q.2 (ξ n q ω)) a a).im / ((n : ℝ) * u.1.im)) ^ (2 * l)
        ∂(μ n) := by
    unfold cmpMomS
    simp only [F.insert_eq n T q hq]
  rw [e]
  refine h1.trans (cmpStep_arith (E.χ_nonneg n) E.C4_nonneg hr hR (cFifthS_nonneg l)
    (cCrude_nonneg D.one_le l) ?_ ((cmpMomS_nonneg l n u.1 a T).trans (hM a T)) (by positivity)
    (hbad u T))
  have h2 := hM a T
  have h3 := hM (lab1 q.2) T
  have h4 := hM (lab2 q.1) T
  unfold cmpMomS at h2 h3 h4
  linarith

/-- One replacement changes an averaged error moment by at most
`cStepY C4 K l*n^(5*ε)*χ*n^(-2)` times the sum of the two moment suprema and a decaying error. -/
theorem cmpStep_Y (F : CmpFam μ p W ξ χ C4 c)
    (D : ModelDet p B A (fun n (u : DomLab N S n) => u.1) K)
    (hη : ∀ (n : ℕ) (u : DomLab N S n), (n : ℝ)⁻¹ ≤ u.1.im) (L : BddLaw.{u} p B A g N S)
    (l : ℕ) {ε D' : ℝ} (hε : 0 < ε) (hD' : 0 < D') :
    ∀ᶠ n : ℕ in atTop, ∀ (u : DomLab N S n) (T : Finset (Sx p n)), ∀ q ∉ T,
      |cmpMomY μ B A W l n u.1 (insert q T) - cmpMomY μ B A W l n u.1 T| ≤
        cStepY C4 K l * (n : ℝ) ^ (5 * ε) * χ n * ((n : ℝ) ^ 2)⁻¹ *
          (cmpM₁ μ B A W l n u.1 + cmpM₂ μ B A W l n u.1 + (n : ℝ) ^ (-D')) := by
  obtain ⟨ε', h⟩ := F.eventually_good D hη L hε hD' (10 * l + 25)
  filter_upwards [h] with n ⟨hn, hr, hR, hχ, hbad⟩ u T q hq
  have E := F.entries fun m => if e : m = n then e ▸ T else ∅
  have hm := E.meas n
  have hl := E.law n
  simp only [dite_true] at hm hl
  have hM := cmpMomS_le_cmpM₂ μ B A W l n u.1
  have hM1 := cmpMomY_le_cmpM₁ μ B A W l n u.1 T
  have h01 := (cmpMomY_nonneg l n u.1 T).trans hM1
  have h02 := (cmpMomS_nonneg l n u.1 (lab1 q.2) T).trans (hM (lab1 q.2) T)
  have h1 := cmpStep_fixed_Y (D.symm_B n) (D.symm_A n) (D.im_z n u) D.one_le hn (hη n u)
    (D.norm_A n) (D.aspect n) hm (fun ω a b => ((hl a b).bdd ω).trans (E.le_one n)) q
    (F.meas_ξ n q) (F.indep_old n T q hq) (F.indep_new n T q hq) hr hχ (hl q.1 q.2).bdd
    (F.bdd_ξ n q) (E.le_one n) (F.moments n T q hq) (hl q.1 q.2).fourth l
  rw [abs_sub_comm]
  have e : cmpMomY μ B A W l n u.1 (insert q T) = ∫ ω, ‖mn (B n) (A n) u.1
      (replaceRealEntry (W n T ω) q.1 q.2 (ξ n q ω)) - mdet (B n) (A n) u.1‖ ^ (2 * l)
        ∂(μ n) := by
    unfold cmpMomY
    simp only [F.insert_eq n T q hq]
  rw [e]
  refine h1.trans (cmpStep_arith (E.χ_nonneg n) E.C4_nonneg hr hR (cFifthY_nonneg l)
    (cCrude_nonneg D.one_le l) ?_ (add_nonneg h01 h02) (by positivity) (hbad u T))
  have h3 := hM (lab1 q.2) T
  have h4 := hM (lab2 q.1) T
  unfold cmpMomS at h3 h4
  unfold cmpMomY at hM1
  linarith

end Step

end AnisotropicLocalLaws
