import AnisotropicLocalLaws.Comparison.FifthDerivative
import AnisotropicLocalLaws.Dyson.LimitingMeasure

/-! # Polynomial derivative bounds for bounded entry matrices

`cmpFifth_norm_J` bounds the resolvent norm polynomially in the dimension.
`cmpFifth_crude` bounds derivatives through order five of the two moment observables.
`cmpFifth_crude_fun` bounds the observables themselves for matrices with entries at most one.
-/


open Finset Filter
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

/-- The constant of the bound `‖J‖ ≤ cNormJ K · N⁵`. -/
def cNormJ (K : ℝ) : ℝ := 1 + K + (1 + (1 + K ^ 2) * K ^ 2)

/-- The constant of the crude bound. -/
def cCrude (K : ℝ) (l : ℕ) : ℝ :=
  (∑ k ∈ range 6, (cPw (2 * l) k + cPw l k)) * 9 ^ l * cNormJ K ^ (5 + 2 * l)

theorem cNormJ_ge {K : ℝ} (hK : 1 ≤ K) : 1 ≤ cNormJ K ∧ K ≤ cNormJ K := by
  have h : 0 ≤ (1 + K ^ 2) * K ^ 2 := by positivity
  unfold cNormJ
  constructor <;> linarith

theorem cCrude_nonneg {K : ℝ} (hK : 1 ≤ K) (l : ℕ) : 0 ≤ cCrude K l := by
  have h := (cNormJ_ge hK).1
  exact mul_nonneg (mul_nonneg (sum_nonneg fun k _ => add_nonneg (cPw_nonneg _ _)
    (cPw_nonneg _ _)) (by positivity)) (by positivity)

variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
variable {B : Matrix p p ℝ} {A : Matrix n n ℝ} {z : ℂ}

theorem cmpFifth_one_le_mul {N η : ℝ} (hN : 1 ≤ N) (hη : N⁻¹ ≤ η) : 1 ≤ N * η := by
  have h0 : 0 < N := by linarith
  have h := mul_le_mul_of_nonneg_left hη h0.le
  rwa [mul_inv_cancel₀ h0.ne'] at h

/-- `‖J‖ ≤ cNormJ K · N⁵` if `‖Z‖ ≤ K N²`. -/
theorem cmpFifth_norm_J (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) {K : ℝ} (hK : 1 ≤ K)
    (hN : (1 : ℝ) ≤ Fintype.card n) (hη : (Fintype.card n : ℝ)⁻¹ ≤ z.im)
    (hAK : ‖A.map Complex.ofReal‖ ≤ K) (M : Matrix n p ℝ)
    (hM : ‖M.map Complex.ofReal‖ ≤ K * (Fintype.card n : ℝ) ^ 2) :
    ‖Jmat B A z M‖ ≤ cNormJ K * (Fintype.card n : ℝ) ^ 5 := by
  have h1 := norm_J_le hB hA hz M
  have h2 := norm_D0_le (p := p) A
  have h3 := norm_W_sq_le A M
  have e4 := cmpFifth_one_le_mul hN hη
  generalize (Fintype.card n : ℝ) = N at *
  have h6 : ‖Wmat A M‖ ^ 2 ≤ (1 + (1 + K ^ 2) * K ^ 2) * N ^ 4 := by
    have e1 : 1 + ‖A.map Complex.ofReal‖ ^ 2 ≤ 1 + K ^ 2 := by gcongr
    have e2 : ‖M.map Complex.ofReal‖ ^ 2 ≤ (K * N ^ 2) ^ 2 := by gcongr
    have e3 : 1 ≤ N ^ 4 := one_le_pow₀ hN
    calc _ ≤ 1 + (1 + K ^ 2) * (K * N ^ 2) ^ 2 :=
          h3.trans (add_le_add le_rfl (mul_le_mul e1 e2 (sq_nonneg _) (by positivity)))
      _ ≤ N ^ 4 + (1 + K ^ 2) * (K * N ^ 2) ^ 2 := by linarith
      _ = _ := by ring
  have h7 : ‖Wmat A M‖ ^ 2 / z.im ≤ (1 + (1 + K ^ 2) * K ^ 2) * N ^ 5 := by
    rw [div_le_iff₀ hz]
    calc _ ≤ (1 + (1 + K ^ 2) * K ^ 2) * N ^ 4 * 1 := by rw [mul_one]; exact h6
      _ ≤ (1 + (1 + K ^ 2) * K ^ 2) * N ^ 4 * (N * z.im) :=
          mul_le_mul_of_nonneg_left e4 (by positivity)
      _ = _ := by ring
  have e5 : 1 ≤ N ^ 5 := one_le_pow₀ hN
  have e6 := mul_le_mul_of_nonneg_left e5 (by linarith : (0 : ℝ) ≤ 1 + K)
  calc _ ≤ (1 + K) * N ^ 5 + (1 + (1 + K ^ 2) * K ^ 2) * N ^ 5 := by linarith
    _ = _ := by rw [cNormJ]; ring

/-- `|m_n - m| ≤ 2 K N`. -/
theorem cmpFifth_Y_le [Nonempty p] [Nonempty n] (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im)
    {K : ℝ} (hN : (1 : ℝ) ≤ Fintype.card n) (hη : (Fintype.card n : ℝ)⁻¹ ≤ z.im)
    (hp : (Fintype.card p : ℝ) ≤ K * Fintype.card n) (M : Matrix n p ℝ) :
    ‖mn B A z M - mdet B A z‖ ≤ 2 * K * Fintype.card n := by
  have h1 := norm_mn_le hB hA hz M
  have h2 := (norm_mdet_le_mass hB hA hz).1
  have h0 : (0 : ℝ) < Fintype.card n := by linarith
  have h3 : z.im⁻¹ ≤ Fintype.card n := inv_le_of_inv_le₀ h0 hη
  have h4 : (Fintype.card n : ℝ)⁻¹ * ((Fintype.card p : ℝ) * z.im⁻¹) ≤ K * Fintype.card n := by
    rw [inv_mul_le_iff₀ h0]
    calc _ ≤ K * Fintype.card n * Fintype.card n :=
          mul_le_mul hp h3 (inv_nonneg.mpr hz.le) ((Nat.cast_nonneg _).trans hp)
      _ = _ := by ring
  have h5 : (Fintype.card p : ℝ) / Fintype.card n / z.im =
      (Fintype.card n : ℝ)⁻¹ * ((Fintype.card p : ℝ) * z.im⁻¹) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]; ring
  rw [h5] at h2
  have := norm_sub_le (mn B A z M) (mdet B A z)
  linarith

/-- `s_a ≤ β` if `β` bounds the entries of `J` and `N η ≥ 1`. -/
theorem cmpFifth_s_le {β : ℝ} (h1 : 1 ≤ (Fintype.card n : ℝ) * z.im) (M : Matrix n p ℝ)
    (hβ : ∀ x y, ‖Jmat B A z M x y‖ ≤ β) (a : Idx p n) :
    (Jmat B A z M a a).im / (Fintype.card n * z.im) ≤ β := by
  have h2 := (Complex.im_le_norm _).trans (hβ a a)
  have h0 : 0 ≤ β := (norm_nonneg _).trans (hβ a a)
  rw [div_le_iff₀ (by linarith)]
  exact h2.trans (le_mul_of_one_le_right h0 h1)

/-- The arithmetic of the crude bound. -/
theorem cmpFifth_arith {K N c : ℝ} (hK : 1 ≤ K) (hN : 1 ≤ N) {l k : ℕ} (hk : k ≤ 5)
    (hc : c ≤ cPw (2 * l) k + cPw l k) :
    c * (cNormJ K * N ^ 5) ^ k * (3 * (cNormJ K * N ^ 5)) ^ (2 * l) ≤
      cCrude K l * N ^ (10 * l + 25) := by
  have hc1 := (cNormJ_ge hK).1
  have hβ : 1 ≤ cNormJ K * N ^ 5 := one_le_mul_of_one_le_of_one_le hc1 (one_le_pow₀ hN)
  have n0 := fun j => add_nonneg (cPw_nonneg (2 * l) j) (cPw_nonneg l j)
  have h1 : c ≤ ∑ j ∈ range 6, (cPw (2 * l) j + cPw l j) :=
    hc.trans (single_le_sum (f := fun j => cPw (2 * l) j + cPw l j)
      (fun j _ => n0 j) (mem_range.mpr (by omega)))
  have h2 : (cNormJ K * N ^ 5) ^ k ≤ (cNormJ K * N ^ 5) ^ 5 := pow_le_pow_right₀ hβ hk
  have hs := sum_nonneg (s := range 6) fun j _ => n0 j
  calc _ ≤ (∑ j ∈ range 6, (cPw (2 * l) j + cPw l j)) * (cNormJ K * N ^ 5) ^ 5 *
        (3 * (cNormJ K * N ^ 5)) ^ (2 * l) :=
        mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) hs) (by positivity)
    _ = _ := by
        have e : (3 : ℝ) ^ (2 * l) = 9 ^ l := by rw [pow_mul]; norm_num
        rw [cCrude, mul_pow 3, e]
        ring

/-- The crude bound at one point: only the matrix `Z_t` at that point enters. -/
theorem cmpFifth_crude_at (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) {K : ℝ} (hK : 1 ≤ K)
    (hN : (1 : ℝ) ≤ Fintype.card n) (hη : (Fintype.card n : ℝ)⁻¹ ≤ z.im)
    (hAK : ‖A.map Complex.ofReal‖ ≤ K) (hp : (Fintype.card p : ℝ) ≤ K * Fintype.card n)
    (Z : Matrix n p ℝ) (s : n × p) (t : ℝ)
    (hM : ‖(replaceRealEntry Z s.1 s.2 t).map Complex.ofReal‖ ≤ K * (Fintype.card n : ℝ) ^ 2)
    (l : ℕ) {k : ℕ} (hk : k ≤ 5) :
    (∀ a, |iteratedDeriv k (fun r => ((Jmat B A z (replaceRealEntry Z s.1 s.2 r) a a).im /
        (Fintype.card n * z.im)) ^ (2 * l)) t| ≤
      cCrude K l * (Fintype.card n : ℝ) ^ (10 * l + 25)) ∧
    |iteratedDeriv k (fun r =>
        ‖mn B A z (replaceRealEntry Z s.1 s.2 r) - mdet B A z‖ ^ (2 * l)) t| ≤
      cCrude K l * (Fintype.card n : ℝ) ^ (10 * l + 25) := by
  have : Nonempty n := ⟨s.1⟩
  have : Nonempty p := ⟨s.2⟩
  have hJ := cmpFifth_norm_J hB hA hz hK hN hη hAK _ hM
  have hβ := fun x y => (norm_entry_le _ x y).trans hJ
  have hs := cmpFifth_s_le (cmpFifth_one_le_mul hN hη) _ hβ
  have hY := cmpFifth_Y_le hB hA hz hN hη hp (replaceRealEntry Z s.1 s.2 t)
  have hc := cNormJ_ge hK
  have hN5 : (Fintype.card n : ℝ) ≤ (Fintype.card n : ℝ) ^ 5 := le_self_pow₀ hN (by norm_num)
  have hβ1 : 1 ≤ cNormJ K * (Fintype.card n : ℝ) ^ 5 :=
    one_le_mul_of_one_le_of_one_le hc.1 (one_le_pow₀ hN)
  have hY' : K * Fintype.card n ≤ cNormJ K * (Fintype.card n : ℝ) ^ 5 :=
    mul_le_mul hc.2 hN5 (by linarith) (by linarith)
  refine ⟨fun a => ?_, ?_⟩
  · have h1 := ((growth_s_diag hB hA hz Z s.1 s.2 a t hβ).mono (by linarith) cImD_nonneg
      (N' := 3 * (cNormJ K * (Fintype.card n : ℝ) ^ 5))
      ((max_le (hs _) (max_le (hs _) (hs _))).trans (by linarith)) (fun _ => le_rfl)
      (by linarith)).powD (2 * l)
    exact (h1.2 k).trans (cmpFifth_arith hK hN hk
      (le_add_of_nonneg_right (cPw_nonneg _ _)))
  · have h1 := ((growth_mn_sub hB hA hz Z s.1 s.2 (mdet B A z) t hβ1 hβ).mono (by linarith)
      cJ_nonneg (N' := 3 * (cNormJ K * (Fintype.card n : ℝ) ^ 5))
      ((add_le_add hY (max_le (hs _) (hs _))).trans (by linarith)) (fun _ => le_rfl)
      (by linarith)).normPow l
    exact (h1.2 k).trans (cmpFifth_arith hK hN hk
      (le_add_of_nonneg_left (cPw_nonneg _ _)))

/-- `‖Z‖ ≤ K N²` if the entries are at most one. -/
theorem cmpFifth_norm_entries {K : ℝ} (hp : (Fintype.card p : ℝ) ≤ K * Fintype.card n)
    (M : Matrix n p ℝ) (hM : ∀ a b, |M a b| ≤ 1) :
    ‖M.map Complex.ofReal‖ ≤ K * (Fintype.card n : ℝ) ^ 2 :=
  (norm_le_card M hM).trans ((mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)).trans
    (le_of_eq (by ring)))

omit [Fintype p] [Fintype n] in
theorem cmpFifth_replace_entries (Z : Matrix n p ℝ) (hZ : ∀ a b, |Z a b| ≤ 1) (s : n × p) {t : ℝ}
    (ht : |t| ≤ 1) (a : n) (b : p) : |replaceRealEntry Z s.1 s.2 t a b| ≤ 1 := by
  by_cases h : a = s.1 ∧ b = s.2
  · obtain ⟨rfl, rfl⟩ := h
    rwa [replaceRealEntry_at]
  · rw [replaceRealEntry_other _ _ _ _ _ _ (not_and_or.mp h)]
    exact hZ a b

/-- For matrices with entries bounded in absolute value by one, derivatives through
order five of both moment observables are bounded by `cCrude K l*N^(10*l+25)`
along replacements in `[-1, 1]`. -/
theorem cmpFifth_crude (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) {K : ℝ} (hK : 1 ≤ K)
    (hN : (1 : ℝ) ≤ Fintype.card n) (hη : (Fintype.card n : ℝ)⁻¹ ≤ z.im)
    (hAK : ‖A.map Complex.ofReal‖ ≤ K) (hp : (Fintype.card p : ℝ) ≤ K * Fintype.card n)
    (Z : Matrix n p ℝ) (hZ : ∀ a b, |Z a b| ≤ 1) (s : n × p) (l : ℕ) {k : ℕ} (hk : k ≤ 5) :
    ∀ t, |t| ≤ 1 →
    (∀ a, |iteratedDeriv k (fun r => ((Jmat B A z (replaceRealEntry Z s.1 s.2 r) a a).im /
        (Fintype.card n * z.im)) ^ (2 * l)) t| ≤
      cCrude K l * (Fintype.card n : ℝ) ^ (10 * l + 25)) ∧
    |iteratedDeriv k (fun r =>
        ‖mn B A z (replaceRealEntry Z s.1 s.2 r) - mdet B A z‖ ^ (2 * l)) t| ≤
      cCrude K l * (Fintype.card n : ℝ) ^ (10 * l + 25) := fun t ht =>
  cmpFifth_crude_at hB hA hz hK hN hη hAK hp Z s t
    (cmpFifth_norm_entries hp _ (cmpFifth_replace_entries Z hZ s ht)) l hk

/-- The functions themselves, for every matrix with entries at most one: `s_a^{2l}` is at most
`(cNormJ K · N⁵)^{2l}` and `|m_n - m|^{2l}` is at most `(2 K N)^{2l}`. -/
theorem cmpFifth_crude_fun [Nonempty p] [Nonempty n] (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im)
    {K : ℝ} (hK : 1 ≤ K)
    (hN : (1 : ℝ) ≤ Fintype.card n) (hη : (Fintype.card n : ℝ)⁻¹ ≤ z.im)
    (hAK : ‖A.map Complex.ofReal‖ ≤ K) (hp : (Fintype.card p : ℝ) ≤ K * Fintype.card n)
    (M : Matrix n p ℝ) (hM : ∀ a b, |M a b| ≤ 1) (l : ℕ) :
    (∀ a, |((Jmat B A z M a a).im / (Fintype.card n * z.im)) ^ (2 * l)| ≤
      (cNormJ K * (Fintype.card n : ℝ) ^ 5) ^ (2 * l)) ∧
    |‖mn B A z M - mdet B A z‖ ^ (2 * l)| ≤ (2 * K * Fintype.card n) ^ (2 * l) := by
  have hJ := cmpFifth_norm_J hB hA hz hK hN hη hAK _ (cmpFifth_norm_entries hp M hM)
  refine ⟨fun a => ?_, ?_⟩
  · have h0 : 0 ≤ (Jmat B A z M a a).im / (Fintype.card n * z.im) :=
      div_nonneg (cmpLine_im_nonneg hB hA hz M a) (by positivity)
    rw [abs_of_nonneg (pow_nonneg h0 _)]
    exact pow_le_pow_left₀ h0 (cmpFifth_s_le (cmpFifth_one_le_mul hN hη) M
      (fun x y => (norm_entry_le _ x y).trans hJ) a) _
  · rw [abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (cmpFifth_Y_le hB hA hz hN hη hp M) _

end AnisotropicLocalLaws
