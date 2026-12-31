import AnisotropicLocalLaws.Examples.TwoToOneSystem
import AnisotropicLocalLaws.LinearStatistics.Atoms

/-! # Support and atoms at column-to-row ratio two

`twoToOneF` is the deterministic law for identity population and zero deformation.
`twoToOne_atom_zero` gives mass `1/2` at zero, and `twoToOne_atom_ne` excludes other atoms.
`twoToOne_supp_eq` identifies the support as zero together with the interval
from `(√2 - 1)²` to `(√2 + 1)²`.
-/

open MeasureTheory Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator
open AnisotropicLocalLaws.StieltjesTransform (stieltjes)

namespace AnisotropicLocalLaws

/-- `F` for `p = 2n`, `A = I`, `B = 0`. -/
noncomputable abbrev twoToOneF (n : ℕ) : Measure ℝ :=
  detLaw (0 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ)

variable {n : ℕ}

/-- `p/n = 2`. -/
theorem twoToOne_ratio (hn : 1 ≤ n) :
    (Fintype.card (Fin (2 * n)) : ℝ) / Fintype.card (Fin n) = 2 := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [Fintype.card_fin, Fintype.card_fin]
  push_cast
  field_simp

/-- `m = 2 s_F` on the upper half plane. -/
theorem twoToOne_mdet_rep (hn : 1 ≤ n) {z : ℂ} (hz : 0 < z.im) :
    mdet (0 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) z =
      2 * stieltjes (twoToOneF n) z := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Fin (2 * n)) := ⟨⟨0, by omega⟩⟩
  have h := mdet_rep (B := (0 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ))
    (A := (1 : Matrix (Fin n) (Fin n) ℝ)) (by simp) (by simp) z hz
  rw [twoToOne_ratio hn] at h
  simpa using h

theorem twoToOne_tendsto_mk (E : ℝ) : Tendsto (fun η : ℝ => (⟨E, η⟩ : ℂ)) (𝓝[>] 0) (𝓝 (E : ℂ)) :=
  tendsto_nhdsWithin_of_tendsto_nhds
    ((continuous_mk (f := fun _ => E) continuous_const continuous_id).tendsto 0)

theorem twoToOne_tendsto_ofReal : Tendsto (fun η : ℝ => (η : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  have h := (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rwa [Complex.ofReal_zero] at h

/-! ### The atoms -/

/-- `F({E}) = 0` for `E ≠ 0`. -/
theorem twoToOne_atom_ne (hn : 1 ≤ n) {E : ℝ} (hE : E ≠ 0) : (twoToOneF n).real {E} = 0 := by
  have h1 := (lss_tendsto_mul_stieltjes (twoToOneF n) E).const_mul 2
  set t : ℂ := 2 * (((twoToOneF n).real {E} : ℂ) * Complex.I) with ht
  have h2 := ((((twoToOne_tendsto_mk E).mul (h1.pow 2)).add
    ((((twoToOne_tendsto_mk E).add_const 1).mul h1).mul twoToOne_tendsto_ofReal)).add
      ((twoToOne_tendsto_ofReal.pow 2).const_mul 2))
  have h3 : (E : ℂ) * t ^ 2 + (E + 1) * t * 0 + 2 * 0 ^ 2 = 0 := by
    refine tendsto_nhds_unique (h2.congr' ?_) tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with η hη
    have hq := twoToOne_quad hn (z := ⟨E, η⟩) hη
    rw [twoToOne_mdet_rep hn (z := ⟨E, η⟩) hη] at hq
    linear_combination (η : ℂ) ^ 2 * hq
  have h4 : t = 0 := by
    have : (E : ℂ) * t ^ 2 = 0 := by linear_combination h3
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (by exact_mod_cast h) hE
    · exact pow_eq_zero_iff (two_ne_zero) |>.mp h
  rw [ht] at h4
  simpa using h4

/-- `|η m(iη)| ≥ 1/2` for `0 < η ≤ 1`. -/
theorem twoToOne_norm_zero (hn : 1 ≤ n) {η : ℝ} (hη : 0 < η) (h1 : η ≤ 1) :
    1 / 2 ≤ ‖(η : ℂ) * mdet (0 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
      (1 : Matrix (Fin n) (Fin n) ℝ) ⟨0, η⟩‖ := by
  have hz : 0 < (⟨0, η⟩ : ℂ).im := hη
  have hS := twoToOneS_im_pos hz
  have hq := twoToOneS_sq ⟨0, η⟩
  have h0 := (twoToOne_facts hz).1
  have hzn : ‖(⟨0, η⟩ : ℂ)‖ = η := by
    have : (⟨0, η⟩ : ℂ) = (η : ℂ) * Complex.I := by apply Complex.ext <;> simp
    rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hη.le]
  have hre : (twoToOneS ⟨0, η⟩).re < 0 := by
    have h := congrArg Complex.im hq
    simp [pow_two] at h
    by_contra hc
    have := mul_nonneg (not_lt.mp hc) hS.le
    linarith
  have a1 : 1 ≤ ‖twoToOneS ⟨0, η⟩ - 1‖ := by
    have h := Complex.abs_re_le_norm (twoToOneS ⟨0, η⟩ - 1)
    rw [Complex.sub_re, Complex.one_re, abs_of_neg (by linarith)] at h
    linarith
  have a2 : ‖twoToOneS ⟨0, η⟩ - 1‖ * ‖1 + twoToOneS ⟨0, η⟩‖ ≤ 7 * η := by
    rw [← norm_mul]
    have e : (twoToOneS ⟨0, η⟩ - 1) * (1 + twoToOneS ⟨0, η⟩) = ⟨0, η⟩ * (⟨0, η⟩ - 6) := by
      linear_combination hq
    rw [e, norm_mul, hzn, mul_comm]
    refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) hη.le
    rw [hzn, show (6 : ℂ) = ((6 : ℝ) : ℂ) by norm_num, Complex.norm_real]
    norm_num
    linarith
  have a3 : ‖1 + twoToOneS ⟨0, η⟩‖ ≤ 7 * η :=
    (le_mul_of_one_le_left (norm_nonneg _) a1).trans a2
  have a4 : ‖twoToOneH ⟨0, η⟩‖ ≤ 4 * η := by
    have e : twoToOneH ⟨0, η⟩ = ((1 + twoToOneS ⟨0, η⟩) + ⟨0, η⟩) / 2 := by rw [twoToOneH]; ring
    rw [e, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, div_le_iff₀ two_pos]
    refine (norm_add_le _ _).trans ?_
    rw [hzn]; linarith
  rw [twoToOne_mdet hn hz, norm_mul, norm_div, norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num,
    Complex.norm_real, Real.norm_of_nonneg hη.le, ← mul_div_assoc,
    le_div_iff₀ (norm_pos_iff.mpr h0)]
  linarith

/-- **`F({0}) = 1/2`.** -/
theorem twoToOne_atom_zero (hn : 1 ≤ n) : (twoToOneF n).real {0} = 1 / 2 := by
  have h1 := (lss_tendsto_mul_stieltjes (twoToOneF n) 0).const_mul 2
  set f : ℝ := (twoToOneF n).real {0} with hf
  have h2 := (((h1.pow 2).const_mul Complex.I).add (((twoToOne_tendsto_mk 0).add_const 1).mul h1)).add
      (twoToOne_tendsto_ofReal.const_mul 2)
  have h3 : Complex.I * (2 * ((f : ℂ) * Complex.I)) ^ 2 +
      ((0 : ℝ) + 1) * (2 * ((f : ℂ) * Complex.I)) + 2 * 0 = 0 := by
    refine tendsto_nhds_unique (h2.congr' ?_) tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with η hη
    have hq := twoToOne_quad hn (z := ⟨0, η⟩) hη
    rw [twoToOne_mdet_rep hn (z := ⟨0, η⟩) hη] at hq
    have hz : (⟨0, η⟩ : ℂ) = (η : ℂ) * Complex.I := by apply Complex.ext <;> simp
    have h5 : (⟨0, η⟩ : ℂ) * (2 * stieltjes (twoToOneF n) ⟨0, η⟩) ^ 2 =
        (η : ℂ) * Complex.I * (2 * stieltjes (twoToOneF n) ⟨0, η⟩) ^ 2 := by rw [← hz]
    linear_combination (η : ℂ) * hq - (η : ℂ) * h5
  have h4 : f * (1 - 2 * f) = 0 := by
    have h := congrArg Complex.im h3
    simp [pow_two] at h
    linarith
  have h6 : f ≠ 0 := fun h0 => by
    have h7 : (1 : ℝ) / 2 ≤ ‖2 * ((f : ℂ) * Complex.I)‖ := by
      refine ge_of_tendsto h1.norm ?_
      filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with η hη
      have h := twoToOne_norm_zero hn hη.1 hη.2
      rw [twoToOne_mdet_rep hn (z := ⟨0, η⟩) hη.1] at h
      rwa [mul_left_comm] at h
    rw [h0] at h7
    norm_num at h7
  have := (mul_eq_zero.mp h4).resolve_left h6
  linarith

/-! ### No mass off `{0} ∪ [l, u]` -/

/-- Away from zero and with discriminant at least `2δ²`, the imaginary part
of the deterministic transform is bounded by the stated constant times the height. -/
theorem twoToOne_im_le (hn : 1 ≤ n) {x η δ R : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hηδ : η ≤ δ)
    (h0 : δ ≤ |x|) (hR : |x - 3| ≤ R) (hD : 2 * δ ^ 2 ≤ (x - 3) ^ 2 - 8) :
    (mdet (0 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ)
      ⟨x, η⟩).im ≤ (1 + 3 / δ) ^ 2 * (1 + R / δ) / 4 * η := by
  have hz : 0 < (⟨x, η⟩ : ℂ).im := hη
  have hq := twoToOne_quad hn hz
  have hm := twoToOne_mdet hn hz
  have hS := twoToOneS_im_pos hz
  have hH := twoToOneH_im (z := ⟨x, η⟩)
  have hSq := twoToOneS_sq ⟨x, η⟩
  have hF := (twoToOne_facts hz).1
  set m := mdet (0 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) ⟨x, η⟩
  -- the bound of `Im S`
  have b1 : (twoToOneS ⟨x, η⟩).im ≤ R / δ * η := by
    generalize twoToOneS ⟨x, η⟩ = S at hS hSq
    have hr := congrArg Complex.re hSq
    have hi := congrArg Complex.im hSq
    simp [pow_two] at hr hi
    have c1 : δ ≤ |S.re| := by
      refine abs_le_of_sq_le_sq' ?_ (abs_nonneg _) |>.2
      rw [sq_abs]
      nlinarith [mul_self_le_mul_self hη.le hηδ, mul_self_nonneg S.im]
    have c2 : |S.re| * S.im = |x - 3| * η := by
      have : S.re * S.im = (x - 3) * η := by linarith
      calc |S.re| * S.im = |S.re * S.im| := by rw [abs_mul, abs_of_pos hS]
        _ = _ := by rw [this, abs_mul, abs_of_pos hη]
    have c3 : δ * S.im ≤ R * η :=
      (mul_le_mul_of_nonneg_right c1 hS.le).trans (c2.le.trans (mul_le_mul_of_nonneg_right hR hη.le))
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
    linarith
  -- the bound of `|m|`
  have b2 : ‖m‖ ≤ 1 + 3 / δ := by
    have d0 : δ ≤ ‖(⟨x, η⟩ : ℂ)‖ := h0.trans (Complex.abs_re_le_norm ⟨x, η⟩)
    generalize (⟨x, η⟩ : ℂ) = z at hq d0
    have hz0 : 0 < ‖z‖ := hδ.trans_le d0
    by_contra hc
    push Not at hc
    have h3 : 0 < 3 / δ := by positivity
    have hm1 : 1 ≤ ‖m‖ := by linarith
    have d1 : ‖z‖ * ‖m‖ ^ 2 ≤ (‖z‖ + 1) * ‖m‖ + 2 := by
      have e : z * m ^ 2 = -((z + 1) * m + 2) := by linear_combination hq
      have := congrArg norm e
      rw [norm_mul, norm_pow, norm_neg] at this
      rw [this]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
      have := norm_add_le z 1
      rw [norm_one] at this
      gcongr
    have d2 : ‖z‖ * ‖m‖ ≤ ‖z‖ + 3 := by
      refine le_of_mul_le_mul_right ?_ (by linarith : 0 < ‖m‖)
      nlinarith
    have d3 : δ * (3 / δ) = 3 := by field_simp
    have d4 : ‖z‖ * (1 + 3 / δ) < ‖z‖ * ‖m‖ := mul_lt_mul_of_pos_left hc hz0
    have d5 : 3 ≤ ‖z‖ * (3 / δ) := d3.ge.trans (mul_le_mul_of_nonneg_right d0 h3.le)
    linarith
  have b3 : m.im = ‖m‖ ^ 2 * (twoToOneH ⟨x, η⟩).im / 2 := by
    rw [hm, Complex.sq_norm, Complex.normSq_div, show (-2 : ℂ) = ((-2 : ℝ) : ℂ) by norm_num,
      Complex.normSq_ofReal, div_eq_mul_inv, Complex.im_ofReal_mul, Complex.inv_im]
    have : Complex.normSq (twoToOneH ⟨x, η⟩) ≠ 0 := (Complex.normSq_pos.mpr hF).ne'
    field_simp
  have b4 : (twoToOneH ⟨x, η⟩).im ≤ (1 + R / δ) * η / 2 := by
    rw [hH]; change (η + _) / 2 ≤ _; linarith
  rw [b3]
  have b5 : 0 ≤ (twoToOneH ⟨x, η⟩).im := (twoToOneH_im_pos hz).le
  have b6 := pow_le_pow_left₀ (norm_nonneg m) b2 2
  have b7 := mul_le_mul b6 b4 b5 (by positivity)
  linarith

/-- **`F` has no mass on `(a, b)`** if `Im m(x + iη) ≤ C η` for `a ≤ x ≤ b` and small `η`. -/
theorem twoToOne_null (hn : 1 ≤ n) {a b C δ : ℝ} (hab : a < b) (hδ : 0 < δ)
    (h : ∀ x ∈ Icc a b, ∀ η : ℝ, 0 < η → η ≤ δ →
      (mdet (0 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ)
        ⟨x, η⟩).im ≤ C * η) : twoToOneF n (Ioo a b) = 0 := by
  have hT := Density.tendsto_interval_im (twoToOneF n) a b hab
  have hl : Tendsto (fun η : ℝ => (b - a) * (C / 2 * η)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Continuous fun η : ℝ => (b - a) * (C / 2 * η) := by fun_prop
    have h2 := h1.tendsto 0
    simp only [mul_zero] at h2
    exact tendsto_nhdsWithin_of_tendsto_nhds h2
  have h3 := le_of_tendsto_of_tendsto hT hl (by
    filter_upwards [Ioc_mem_nhdsGT hδ] with η hη
    have h4 : (b - a) * (C / 2 * η) = ∫ _ in a..b, C / 2 * η := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [h4]
    refine intervalIntegral.integral_mono_on hab.le
      (intervalIntegrable_im _ a b hη.1) intervalIntegrable_const fun x hx => ?_
    have e : (x : ℂ) + (η : ℂ) * Complex.I = ⟨x, η⟩ := by apply Complex.ext <;> simp
    have h5 := h x hx η hη.1 hη.2
    rw [twoToOne_mdet_rep hn (z := ⟨x, η⟩) hη.1, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      Complex.im_ofReal_mul] at h5
    rw [e]
    change (stieltjes (twoToOneF n) ⟨x, η⟩).im ≤ _
    linarith)
  have h5 : ∀ s : Set ℝ, 0 ≤ (twoToOneF n).real s := fun s => measureReal_nonneg
  have h6 := nonpos_of_mul_nonpos_right h3 Real.pi_pos
  exact (measureReal_eq_zero_iff).mp
    (le_antisymm (by linarith [h5 {a}, h5 {b}]) (h5 _))

/-- Off `[l, u]` the discriminant `(x - 3)² - 8` is positive. -/
theorem twoToOne_disc_pos {x : ℝ} (hx : x ∉ Icc twoToOneL twoToOneU) : 0 < (x - 3) ^ 2 - 8 := by
  rw [← twoToOne_disc]
  have h := twoToOne_five_lt
  by_cases h1 : x < twoToOneL
  · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  · have h2 : twoToOneU < x := by
      by_contra hc
      exact hx ⟨not_lt.mp h1, not_lt.mp hc⟩
    exact mul_pos (by linarith) (by linarith)

/-- A point off `{0} ∪ [l, u]` is not in the support. -/
theorem twoToOne_notMem (hn : 1 ≤ n) {x : ℝ} (h0 : x ≠ 0) (hx : x ∉ Icc twoToOneL twoToOneU) :
    x ∉ (twoToOneF n).support := by
  have hopen : IsOpen ({0}ᶜ ∩ (Icc twoToOneL twoToOneU)ᶜ) :=
    isOpen_compl_singleton.inter isClosed_Icc.isOpen_compl
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hopen x ⟨h0, hx⟩
  have hsub : ∀ y ∈ Icc (x - r / 2) (x + r / 2), y ≠ 0 ∧ y ∉ Icc twoToOneL twoToOneU := fun y hy =>
    hb (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])
  have hne : (Icc (x - r / 2) (x + r / 2)).Nonempty := ⟨x, by constructor <;> linarith⟩
  obtain ⟨y, hy, hmin⟩ := isCompact_Icc.exists_isMinOn hne
    (f := fun y : ℝ => min |y| ((y - 3) ^ 2 - 8)) (by fun_prop)
  set g := min |y| ((y - 3) ^ 2 - 8) with hg
  have hg0 : 0 < g :=
    lt_min (abs_pos.mpr (hsub y hy).1) (twoToOne_disc_pos (hsub y hy).2)
  have hδ : 0 < min g (1 / 2) := lt_min hg0 (by norm_num)
  have d1 := min_le_left g (1 / 2)
  have d2 := min_le_right g (1 / 2)
  have hz := twoToOne_null hn (a := x - r / 2) (b := x + r / 2) (by linarith) hδ
    fun t ht η hη hηδ => by
      have hgt : g ≤ min |t| ((t - 3) ^ 2 - 8) := hmin ht
      refine twoToOne_im_le hn (R := |x - 3| + r / 2) hδ hη hηδ ?_ ?_ ?_
      · exact d1.trans (hgt.trans (min_le_left _ _))
      · have h1 : |t - x| ≤ r / 2 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have h2 := abs_add_le (t - x) (x - 3)
        rw [sub_add_sub_cancel] at h2
        linarith
      · have h1 := hgt.trans (min_le_right _ _)
        nlinarith
  exact Measure.notMem_support_iff_exists.mpr
    ⟨Ioo (x - r / 2) (x + r / 2), Ioo_mem_nhds (by linarith) (by linarith), hz⟩

/-! ### The support -/

/-- The boundary value off the support: `x m² + (x + 1) m + 2 = 0` for `m = 2 stj F x`. -/
theorem twoToOne_quad_off (hn : 1 ≤ n) {x : ℝ} (hx : x ∉ (twoToOneF n).support) :
    x * (2 * stj (twoToOneF n) x) ^ 2 + (x + 1) * (2 * stj (twoToOneF n) x) + 2 = 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Fin (2 * n)) := ⟨⟨0, by omega⟩⟩
  have h1 := tendsto_mdet_off (B := (0 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ))
    (A := (1 : Matrix (Fin n) (Fin n) ℝ)) (by simp) (by simp) hx
  rw [twoToOne_ratio hn] at h1
  have h2 := (((twoToOne_tendsto_mk x).mul (h1.pow 2)).add
    (((twoToOne_tendsto_mk x).add_const 1).mul h1)).add_const 2
  have h3 := tendsto_nhds_unique (h2.congr' (f₂ := fun _ => (0 : ℂ)) (by
    filter_upwards [self_mem_nhdsWithin] with η hη
    exact twoToOne_quad hn (z := ⟨x, η⟩) hη)) tendsto_const_nhds
  exact_mod_cast h3

/-- **`supp F = {0} ∪ [(√2 - 1)², (√2 + 1)²]`** for `p = 2n`, `A = I`, `B = 0`, `n ≥ 1`. -/
theorem twoToOne_supp_eq (hn : 1 ≤ n) :
    (twoToOneF n).support = (({0} : Finset ℝ) : Set ℝ) ∪ ⋃ _ : Unit, Icc twoToOneL twoToOneU := by
  rw [iUnion_const, Finset.coe_singleton]
  refine Subset.antisymm (fun x hx => ?_) (union_subset ?_ ?_)
  · by_contra hc
    rw [mem_union, not_or] at hc
    exact twoToOne_notMem hn hc.1 hc.2 hx
  · rw [singleton_subset_iff, Measure.mem_support_iff_forall]
    intro U hU
    have h : 0 < twoToOneF n {0} := by
      have h1 := twoToOne_atom_zero hn
      refine pos_iff_ne_zero.mpr fun h0 => ?_
      rw [measureReal_def, h0] at h1
      norm_num at h1
    exact h.trans_le (measure_mono (singleton_subset_iff.mpr (mem_of_mem_nhds hU)))
  · have hio : Ioo twoToOneL twoToOneU ⊆ (twoToOneF n).support := fun x hx => by
      by_contra hc
      have h1 := twoToOne_quad_off hn hc
      have h2 := twoToOne_disc x
      have h3 : (x - twoToOneL) * (x - twoToOneU) < 0 :=
        mul_neg_of_pos_of_neg (by linarith [hx.1]) (by linarith [hx.2])
      have h4 : (2 * x * (2 * stj (twoToOneF n) x) + (x + 1)) ^ 2 = (x - 3) ^ 2 - 8 := by
        linear_combination 4 * x * h1
      linarith [sq_nonneg (2 * x * (2 * stj (twoToOneF n) x) + (x + 1))]
    rw [← closure_Ioo (by linarith [twoToOne_five_lt] : twoToOneL ≠ twoToOneU)]
    exact closure_minimal hio Measure.isClosed_support

end AnisotropicLocalLaws
