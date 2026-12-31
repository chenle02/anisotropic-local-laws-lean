import AnisotropicLocalLaws.Eigenvalues.FixedDistance

/-! # Error scales for spectral exclusion

`compErr_le_g` bounds the scaled comparison error using a lower bound for its stability weight.
`eta_numbers` gives identities and inequalities for the adaptive height
`η = n^{-1+ε/16}/√κ` when `n^{-2/3+ε/2} ≤ κ ≤ 1`.
-/

open MeasureTheory Filter Finset
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

/-- With `s = (nη)⁻¹`, `n^{-1/2} ≤ s ≤ 1`, `η ≤ s`, `0 ≤ Im m ≤ C₁s`
and `0 < k ≤ min(g,1)`, the scaled comparison error is at most `Kfix C₁ Cm * s/k`. -/
theorem compErr_le_g {U : ℕ → Type*} {z : ∀ n, U n → ℂ} {im_m g : ∀ n, U n → ℝ} {C1 Cm k : ℝ}
    (hC1 : 1 ≤ C1) (hCm : 0 ≤ Cm) {n : ℕ} (hn : 1 ≤ n) {u : U n} (hη : 0 < (z n u).im)
    (hs1 : ((n : ℝ) * (z n u).im)⁻¹ ≤ 1) (hηs : (z n u).im ≤ ((n : ℝ) * (z n u).im)⁻¹)
    (hns : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ((n : ℝ) * (z n u).im)⁻¹)
    (hI0 : 0 ≤ im_m n u) (hI : im_m n u ≤ C1 * ((n : ℝ) * (z n u).im)⁻¹)
    (hk0 : 0 < k) (hk1 : k ≤ 1) (hg : k ≤ g n u) :
    (n : ℝ) * (z n u).im * compErr z im_m g Cm n u ≤
      Kfix C1 Cm * (((n : ℝ) * (z n u).im)⁻¹ / k) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set η := (z n u).im
  set I := im_m n u
  set s := ((n : ℝ) * η)⁻¹ with hs
  set x := (n : ℝ) ^ (-(1 / 2 : ℝ)) with hx
  have hnη : 0 < (n : ℝ) * η := by positivity
  have hs0 : 0 < s := inv_pos.mpr hnη
  have hsk : s ≤ s / k := le_div_self hs0.le hk0 hk1
  have hx0 : 0 ≤ x := Real.rpow_nonneg hn0.le _
  have hxx : x ^ 2 = (n : ℝ)⁻¹ := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num [Real.rpow_neg_one]
  -- `Ψ`
  have hΨ : PsiT z im_m n u = √(I * s) + s := by
    unfold PsiT
    congr 2
    rw [hs]; field_simp
    exact mul_div_cancel_right₀ _ hη.ne'
  set Ψ := PsiT z im_m n u
  have hsq : √(I * s) ≤ C1 * s := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hI hs0.le,
      mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ C1 - 1) (by linarith : (0 : ℝ) ≤ C1))
        (sq_nonneg s)]
  have hΨ0 : 0 ≤ Ψ := by rw [hΨ]; positivity
  have hΨs : Ψ ≤ 2 * C1 * s := by rw [hΨ]; nlinarith
  have hrho : ∀ φ : ∀ n, U n → ℝ, rho2 z im_m φ n u = (I + φ n u) * s := by
    intro φ
    unfold rho2 nrho
    rw [hs]; field_simp
    exact mul_div_cancel_right₀ _ hη.ne'
  have hnηs : (n : ℝ) * η * s = 1 := mul_inv_cancel₀ hnη.ne'
  -- `Φ`
  set φ : ∀ n, U n → ℝ := fun n u => Cm * (n : ℝ) ^ (-(1 / 2 : ℝ)) + PsiT z im_m n u with hφ
  have hφv : φ n u = Cm * x + Ψ := rfl
  have hφ0 : 0 ≤ φ n u := by rw [hφv]; positivity
  have hφs : φ n u ≤ (Cm + 2 * C1) * s := by
    rw [hφv]; nlinarith [mul_le_mul_of_nonneg_left hns hCm]
  have hφ1 : φ n u ≤ Cm + 2 * C1 :=
    hφs.trans (mul_le_of_le_one_right (by positivity) hs1)
  set Φ := PhiT z im_m φ (fun n => Cm * (n : ℝ) ^ (-(1 / 2 : ℝ))) n u with hΦ
  have hr0 : 0 ≤ (I + φ n u) * s := by positivity
  have hΦv : Φ = (1 + φ n u) ^ 3 * (Cm * x + √((I + φ n u) * s)) := by
    rw [hΦ, PhiT, rr, hrho]
  have hΦ0 : 0 ≤ Φ := by rw [hΦv]; positivity
  have hΦ2 : Φ ^ 2 ≤ (1 + (Cm + 2 * C1)) ^ 6 * (2 * (Cm ^ 2 * (n : ℝ)⁻¹ + (I + φ n u) * s)) := by
    have h1 : (Cm * x + √((I + φ n u) * s)) ^ 2 ≤ 2 * (Cm ^ 2 * (n : ℝ)⁻¹ + (I + φ n u) * s) := by
      have := Real.sq_sqrt hr0
      rw [← hxx]
      nlinarith [sq_nonneg (Cm * x - √((I + φ n u) * s))]
    rw [hΦv, mul_pow, ← pow_mul]
    gcongr
  have hdiv : Φ ^ 2 / (g n u + Φ) ≤ Φ ^ 2 / k :=
    div_le_div_of_nonneg_left (sq_nonneg _) hk0 (by linarith)
  -- assembly
  have t1 : (n : ℝ) * η * rho2 z im_m (PsiT z im_m) n u ≤ 3 * C1 * (s / k) := by
    rw [hrho]
    calc (n : ℝ) * η * ((I + Ψ) * s) = (I + Ψ) * ((n : ℝ) * η * s) := by ring
      _ = I + Ψ := by rw [hnηs, mul_one]
      _ ≤ 3 * C1 * s := by linarith
      _ ≤ _ := by gcongr
  have t2 : (n : ℝ) * η * Ψ ^ 2 ≤ 4 * C1 ^ 2 * (s / k) := by
    calc (n : ℝ) * η * Ψ ^ 2 ≤ (n : ℝ) * η * (2 * C1 * s) ^ 2 := by gcongr
      _ = 4 * C1 ^ 2 * s * ((n : ℝ) * η * s) := by ring
      _ = 4 * C1 ^ 2 * s := by rw [hnηs, mul_one]
      _ ≤ _ := by gcongr
  have t3 : (n : ℝ) * η * (Φ ^ 2 / (g n u + Φ)) ≤
      2 * (1 + (Cm + 2 * C1)) ^ 6 * (Cm ^ 2 + C1 + (Cm + 2 * C1)) * (s / k) := by
    calc (n : ℝ) * η * (Φ ^ 2 / (g n u + Φ))
        ≤ (n : ℝ) * η * ((1 + (Cm + 2 * C1)) ^ 6 *
            (2 * (Cm ^ 2 * (n : ℝ)⁻¹ + (I + φ n u) * s)) / k) := by
          exact mul_le_mul_of_nonneg_left
            (hdiv.trans (div_le_div_of_nonneg_right hΦ2 hk0.le)) hnη.le
      _ = 2 * (1 + (Cm + 2 * C1)) ^ 6 *
            (Cm ^ 2 * η * ((n : ℝ) * (n : ℝ)⁻¹) + (I + φ n u) * ((n : ℝ) * η * s)) / k := by ring
      _ = 2 * (1 + (Cm + 2 * C1)) ^ 6 * (Cm ^ 2 * η + (I + φ n u)) / k := by
          rw [hnηs, mul_inv_cancel₀ hn0.ne', mul_one, mul_one]
      _ ≤ 2 * (1 + (Cm + 2 * C1)) ^ 6 *
            (Cm ^ 2 * s + (C1 * s + (Cm + 2 * C1) * s)) / k := by gcongr
      _ = _ := by ring
  unfold compErr Kfix
  change (n : ℝ) * η * (rho2 z im_m (PsiT z im_m) n u + Ψ ^ 2 + Φ ^ 2 / (g n u + Φ)) ≤ _
  rw [mul_add, mul_add]
  linarith

/-- For `n ≥ 1`, `ε ≥ 0` and `n^{-2/3+ε/2} ≤ κ ≤ 1`, set `k = √κ`,
`δ = n^{-ε/16}` and `η = n^{-1+ε/16}/k`. Then `0 < k,δ ≤ 1`, `(nη)⁻¹ = kδ`,
`n^{-1/2} ≤ kδ`, `η ≤ k²δ¹¹`, `η ≤ kδ` and `n^{-1+ε/16} ≤ η`. -/
theorem eta_numbers {n : ℕ} (hn : 1 ≤ n) {ε κ : ℝ} (hε : 0 ≤ ε) (hκ1 : κ ≤ 1)
    (hκ : (n : ℝ) ^ (-(2 / 3 : ℝ) + ε / 2) ≤ κ) :
    (0 < √κ ∧ √κ ≤ 1) ∧ (0 < (n : ℝ) ^ (-(ε / 16)) ∧ (n : ℝ) ^ (-(ε / 16)) ≤ 1) ∧
      ((n : ℝ) * ((n : ℝ) ^ (-1 + ε / 16) * (√κ)⁻¹))⁻¹ = √κ * (n : ℝ) ^ (-(ε / 16)) ∧
      (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ √κ * (n : ℝ) ^ (-(ε / 16)) ∧
      (n : ℝ) ^ (-1 + ε / 16) * (√κ)⁻¹ ≤ √κ ^ 2 * ((n : ℝ) ^ (-(ε / 16))) ^ 11 ∧
      (n : ℝ) ^ (-1 + ε / 16) * (√κ)⁻¹ ≤ √κ * (n : ℝ) ^ (-(ε / 16)) ∧
      (n : ℝ) ^ (-1 + ε / 16) ≤ (n : ℝ) ^ (-1 + ε / 16) * (√κ)⁻¹ := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0 : ℝ) < n := by linarith
  have hκ0 : 0 < κ := (Real.rpow_pos_of_pos h0 _).trans_le hκ
  have hk0 : 0 < √κ := Real.sqrt_pos.mpr hκ0
  have hk1 : √κ ≤ 1 := Real.sqrt_le_one.mpr hκ1
  have hkl : (n : ℝ) ^ (-(1 / 3 : ℝ) + ε / 4) ≤ √κ := by
    refine Real.le_sqrt_of_sq_le (le_trans (le_of_eq ?_) hκ)
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]; congr 1; push_cast; ring
  set k := √κ
  set δ := (n : ℝ) ^ (-(ε / 16)) with hδ
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos h0 _
  have hδ1 : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
  have e1 : (n : ℝ) ^ (-1 + ε / 16) = (n : ℝ)⁻¹ * δ⁻¹ := by
    rw [Real.rpow_add h0, Real.rpow_neg_one, hδ, Real.rpow_neg h0.le, inv_inv]
  -- `n⁻¹ ≤ k³ δ¹²`
  have hb : (n : ℝ)⁻¹ ≤ k ^ 3 * δ ^ 12 := by
    calc (n : ℝ)⁻¹ = ((n : ℝ) ^ (-(1 / 3 : ℝ) + ε / 4)) ^ 3 * δ ^ 12 := by
          rw [hδ, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul h0.le,
            ← Real.rpow_mul h0.le, ← Real.rpow_add h0, ← Real.rpow_neg_one]
          congr 1; push_cast; ring
      _ ≤ _ := by gcongr
  have hη : (n : ℝ) ^ (-1 + ε / 16) * k⁻¹ ≤ k ^ 2 * δ ^ 11 := by
    rw [e1]
    calc (n : ℝ)⁻¹ * δ⁻¹ * k⁻¹ ≤ k ^ 3 * δ ^ 12 * δ⁻¹ * k⁻¹ := by gcongr
      _ = _ := by field_simp
  refine ⟨⟨hk0, hk1⟩, ⟨hδ0, hδ1⟩, ?_, ?_, hη, hη.trans ?_, ?_⟩
  · rw [e1]; field_simp
  · refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    calc ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (n : ℝ)⁻¹ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]; norm_num [Real.rpow_neg_one]
      _ ≤ k ^ 3 * δ ^ 12 := hb
      _ ≤ k ^ 2 * δ ^ 2 := mul_le_mul (pow_le_pow_of_le_one hk0.le hk1 (by norm_num))
          (pow_le_pow_of_le_one hδ0.le hδ1 (by norm_num)) (by positivity) (by positivity)
      _ = _ := by ring
  · calc k ^ 2 * δ ^ 11 ≤ k ^ 1 * δ ^ 1 :=
          mul_le_mul (pow_le_pow_of_le_one hk0.le hk1 (by norm_num))
            (pow_le_pow_of_le_one hδ0.le hδ1 (by norm_num)) (by positivity) (by positivity)
      _ = _ := by rw [pow_one, pow_one]
  · exact le_mul_of_one_le_right (Real.rpow_nonneg h0.le _) ((one_le_inv₀ hk0).mpr hk1)

end AnisotropicLocalLaws
