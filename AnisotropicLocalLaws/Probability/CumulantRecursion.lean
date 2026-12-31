import Mathlib.Probability.Moments.MGFAnalytic

/-! # Moment–cumulant recursion and truncation scales

`cumulant` defines real cumulants by derivatives of the cumulant generating function.
`moment_succ_eq_sum_cumulant_mul_moment` gives the moment–cumulant recursion.
`scale_mul_le` compares products of truncation scales.
`cumulant_succ_bound` bounds the next cumulant from lower cumulants and moment bounds.
-/

open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal NNReal Topology

namespace AnisotropicLocalLaws.CumulantRecursion

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ}

/-- The `n`th derivative of the cumulant generating function at zero. -/
noncomputable def cumulant (n : ℕ) (X : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  iteratedDeriv n (cgf X μ) 0

@[simp]
theorem cumulant_one_eq_deriv_cgf :
    cumulant 1 X μ = deriv (cgf X μ) 0 := by
  simp [cumulant, iteratedDeriv_one]

/-- **`mgf' = cgf' · mgf`** near zero, the differentiated form of
`exp (cgf) = mgf`. -/
theorem deriv_mgf_eventuallyEq [NeZero μ]
    (h : (0 : ℝ) ∈ interior (integrableExpSet X μ)) :
    deriv (mgf X μ) =ᶠ[𝓝 0] deriv (cgf X μ) * mgf X μ := by
  filter_upwards [isOpen_interior.mem_nhds h] with t ht
  have hint : Integrable (fun ω => Real.exp (t * X ω)) μ :=
    interior_subset (s := integrableExpSet X μ) ht
  have hpos : 0 < mgf X μ t := mgf_pos' (NeZero.ne μ) hint
  have hd : deriv (cgf X μ) t = deriv (mgf X μ) t / mgf X μ t := by
    have : cgf X μ =ᶠ[𝓝 t] fun s => Real.log (mgf X μ s) := by
      filter_upwards [isOpen_interior.mem_nhds ht] with s _ using rfl
    rw [this.deriv_eq, deriv.log (differentiableAt_mgf ht) hpos.ne']
  simp only [Pi.mul_apply, hd]
  field_simp

/-- When exponential moments exist near zero, the moment of order `n + 1`
is the binomial sum of cumulants times the complementary moments. -/
theorem moment_succ_eq_sum_cumulant_mul_moment [NeZero μ]
    (h : (0 : ℝ) ∈ interior (integrableExpSet X μ)) (n : ℕ) :
    μ[X ^ (n + 1)] = ∑ j ∈ Finset.range (n + 1),
      (n.choose j : ℝ) * cumulant (j + 1) X μ * μ[X ^ (n - j)] := by
  have hdc : ContDiffAt ℝ n (deriv (cgf X μ)) 0 := (analyticAt_cgf h).deriv.contDiffAt
  have hm : ContDiffAt ℝ n (mgf X μ) 0 := (analyticAt_mgf h).contDiffAt
  calc μ[X ^ (n + 1)]
      = iteratedDeriv (n + 1) (mgf X μ) 0 := (iteratedDeriv_mgf_zero h (n + 1)).symm
    _ = iteratedDeriv n (deriv (mgf X μ)) 0 := by rw [iteratedDeriv_succ']
    _ = iteratedDeriv n (deriv (cgf X μ) * mgf X μ) 0 :=
        (deriv_mgf_eventuallyEq h).iteratedDeriv_eq n
    _ = ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ)
          * iteratedDeriv j (deriv (cgf X μ)) 0 * iteratedDeriv (n - j) (mgf X μ) 0 :=
        iteratedDeriv_mul hdc hm
    _ = ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) * cumulant (j + 1) X μ * μ[X ^ (n - j)] := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [iteratedDeriv_mgf_zero h, cumulant, iteratedDeriv_succ']

/-- The zeroth moment of a variable on a probability space equals one. -/
theorem moment_zero [IsProbabilityMeasure μ] : μ[X ^ 0] = 1 := by simp

/-- On a probability space with exponential moments near zero, the cumulant
of order `n + 1` equals that moment minus the lower-cumulant terms of the recursion. -/
theorem cumulant_succ_eq_moment_sub [IsProbabilityMeasure μ]
    (h : (0 : ℝ) ∈ interior (integrableExpSet X μ)) (n : ℕ) :
    cumulant (n + 1) X μ = μ[X ^ (n + 1)] - ∑ j ∈ Finset.range n,
      (n.choose j : ℝ) * cumulant (j + 1) X μ * μ[X ^ (n - j)] := by
  have hsplit := moment_succ_eq_sum_cumulant_mul_moment (μ := μ) (X := X) h n
  rw [Finset.sum_range_succ] at hsplit
  simp only [Nat.choose_self, Nat.sub_self, moment_zero, Nat.cast_one, one_mul, mul_one]
    at hsplit
  linarith [hsplit]

/-- The first cumulant is the mean. -/
theorem cumulant_one [IsProbabilityMeasure μ]
    (h : (0 : ℝ) ∈ interior (integrableExpSet X μ)) :
    cumulant 1 X μ = μ[X] := by
  rw [cumulant_one_eq_deriv_cgf, deriv_cgf_zero h]
  simp

section Centered

variable [IsProbabilityMeasure μ]

/-- For a centred variable the first cumulant vanishes. -/
theorem cumulant_one_eq_zero_of_centered
    (h : (0 : ℝ) ∈ interior (integrableExpSet X μ)) (hc : μ[X] = 0) :
    cumulant 1 X μ = 0 := by
  rw [cumulant_one h, hc]

/-- For a centred variable the second cumulant is the second moment. -/
theorem cumulant_two_eq_moment_of_centered
    (h : (0 : ℝ) ∈ interior (integrableExpSet X μ)) (hc : μ[X] = 0) :
    cumulant 2 X μ = μ[X ^ 2] := by
  have := cumulant_succ_eq_moment_sub (μ := μ) (X := X) h 1
  simpa [Finset.sum_range_one, cumulant_one_eq_zero_of_centered h hc] using this

end Centered

/-- The absolute cumulant of order `n + 1` is bounded by its absolute moment
plus the binomial sum of absolute cumulants times absolute moments. -/
theorem abs_cumulant_succ_le [IsProbabilityMeasure μ]
    (h : (0 : ℝ) ∈ interior (integrableExpSet X μ)) (n : ℕ) :
    |cumulant (n + 1) X μ| ≤ |μ[X ^ (n + 1)]| + ∑ j ∈ Finset.range n,
      (n.choose j : ℝ) * |cumulant (j + 1) X μ| * |μ[X ^ (n - j)]| := by
  rw [cumulant_succ_eq_moment_sub h n]
  refine (abs_sub _ _).trans ?_
  gcongr
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (n.choose j : ℝ))]

/-! ### Comparison of truncation scales -/

/-- For positive `n`, `q` with `n⁻¹ ≤ q²` and real `a ≥ 2`,
`n^(-a) q^(r - 2a) ≤ n⁻² q^(r - 4)`. -/
theorem scale_collapse {n q a r : ℝ} (hn : 0 < n) (hq : 0 < q)
    (hnq : n ^ (-(1 : ℝ)) ≤ q ^ (2 : ℝ)) (ha : 2 ≤ a) :
    n ^ (-a) * q ^ (r - 2 * a) ≤ n ^ (-(2 : ℝ)) * q ^ (r - 4) := by
  set c : ℝ := n ^ (-(1 : ℝ)) * q ^ (-(2 : ℝ)) with hc
  have hcpos : 0 < c := by positivity
  have hcle : c ≤ 1 := by
    rw [hc, Real.rpow_neg hq.le, ← div_eq_mul_inv, div_le_one (by positivity)]
    exact hnq
  have key : c ^ (a - 2) ≤ 1 := Real.rpow_le_one hcpos.le hcle (by linarith)
  have hexp : n ^ (-a) * q ^ (r - 2 * a)
      = (n ^ (-(2 : ℝ)) * q ^ (r - 4)) * c ^ (a - 2) := by
    rw [hc, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hn.le, ← Real.rpow_mul hq.le]
    rw [show n ^ (-(2 : ℝ)) * q ^ (r - 4) * (n ^ (-1 * (a - 2)) * q ^ (-2 * (a - 2)))
          = (n ^ (-(2 : ℝ)) * n ^ (-1 * (a - 2))) * (q ^ (r - 4) * q ^ (-2 * (a - 2))) from by
        ring]
    rw [← Real.rpow_add hn, ← Real.rpow_add hq]
    ring_nf
  rw [hexp]
  have hbase : 0 < n ^ (-(2 : ℝ)) * q ^ (r - 4) := by positivity
  nlinarith [key, hbase]

/-! ### Products of truncation scales -/

/-- The exponent `min(j, 4) / 2` for a moment of order `j`. -/
noncomputable def scaleExp (j : ℕ) : ℝ := ((min j 4 : ℕ) : ℝ) / 2

/-- The scale `n^(-min(j, 4)/2) q^(j - min(j, 4))` for moments and cumulants. -/
noncomputable def scale (n q : ℝ) (j : ℕ) : ℝ :=
  n ^ (-(scaleExp j)) * q ^ ((j : ℝ) - 2 * scaleExp j)

theorem one_le_scaleExp {j : ℕ} (hj : 2 ≤ j) : 1 ≤ scaleExp j := by
  unfold scaleExp
  have h2 : (2 : ℕ) ≤ min j 4 := Nat.le_min.mpr ⟨hj, by norm_num⟩
  have : (2 : ℝ) ≤ ((min j 4 : ℕ) : ℝ) := by exact_mod_cast h2
  linarith

theorem scaleExp_of_four_le {j : ℕ} (hj : 4 ≤ j) : scaleExp j = 2 := by
  unfold scaleExp
  rw [Nat.min_eq_right hj]; norm_num

/-- For positive `n`, `q` with `n⁻¹ ≤ q²`, the product of the scales
at orders `j, k ≥ 2` is at most the scale at order `j + k`. -/
theorem scale_mul_le {n q : ℝ} (hn : 0 < n) (hq : 0 < q)
    (hnq : n ^ (-(1 : ℝ)) ≤ q ^ (2 : ℝ)) {j k : ℕ} (hj : 2 ≤ j) (hk : 2 ≤ k) :
    scale n q j * scale n q k ≤ scale n q (j + k) := by
  have hsum : (4 : ℕ) ≤ j + k := by omega
  have hA : 2 ≤ scaleExp j + scaleExp k := by
    have := one_le_scaleExp hj; have := one_le_scaleExp hk; linarith
  have hcomb : scale n q j * scale n q k
      = n ^ (-(scaleExp j + scaleExp k))
        * q ^ (((j + k : ℕ) : ℝ) - 2 * (scaleExp j + scaleExp k)) := by
    unfold scale
    rw [show n ^ (-(scaleExp j)) * q ^ ((j : ℝ) - 2 * scaleExp j)
          * (n ^ (-(scaleExp k)) * q ^ ((k : ℝ) - 2 * scaleExp k))
        = (n ^ (-(scaleExp j)) * n ^ (-(scaleExp k)))
          * (q ^ ((j : ℝ) - 2 * scaleExp j) * q ^ ((k : ℝ) - 2 * scaleExp k)) from by ring]
    rw [← Real.rpow_add hn, ← Real.rpow_add hq]
    push_cast
    ring_nf
  rw [hcomb, scale, scaleExp_of_four_le hsum, show (2:ℝ) * 2 = 4 from by norm_num]
  exact scale_collapse hn hq hnq hA

theorem scale_pos {n q : ℝ} (hn : 0 < n) (hq : 0 < q) (j : ℕ) : 0 < scale n q j := by
  unfold scale; positivity

/-- A cumulant bound at order `j ≥ 2` and a moment bound at order `k ≥ 2`
give a bound on their product at the scale of order `j + k`. -/
theorem cumulant_moment_term_le {n q Cj Kk : ℝ} (hn : 0 < n) (hq : 0 < q)
    (hnq : n ^ (-(1 : ℝ)) ≤ q ^ (2 : ℝ)) {j k : ℕ} (hj : 2 ≤ j) (hk : 2 ≤ k)
    (hCj : 0 ≤ Cj) (hKk : 0 ≤ Kk)
    (hcj : |cumulant j X μ| ≤ Cj * scale n q j)
    (hmk : |μ[X ^ k]| ≤ Kk * scale n q k) :
    |cumulant j X μ| * |μ[X ^ k]| ≤ (Cj * Kk) * scale n q (j + k) := by
  have hsj := scale_pos hn hq j
  have hsk := scale_pos hn hq k
  calc |cumulant j X μ| * |μ[X ^ k]|
      ≤ (Cj * scale n q j) * (Kk * scale n q k) :=
        mul_le_mul hcj hmk (abs_nonneg _) (by positivity)
    _ = (Cj * Kk) * (scale n q j * scale n q k) := by ring
    _ ≤ (Cj * Kk) * scale n q (j + k) := by
        exact mul_le_mul_of_nonneg_left (scale_mul_le hn hq hnq hj hk) (by positivity)

/-- For a centered variable with the stated scale bounds on moments and
cumulants through order `r ≥ 2`, the next cumulant is bounded by
`(K + 2^r * C * K)` times the scale at order `r + 1`. -/
theorem cumulant_succ_bound {n q C K : ℝ} (hn : 0 < n) (hq : 0 < q)
    (hnq : n ^ (-(1 : ℝ)) ≤ q ^ (2 : ℝ)) [IsProbabilityMeasure μ]
    (h : (0 : ℝ) ∈ interior (integrableExpSet X μ))
    (hC : 0 ≤ C) (hK : 0 ≤ K) {r : ℕ} (hr : 2 ≤ r)
    (hIH : ∀ j, 2 ≤ j → j ≤ r → |cumulant j X μ| ≤ C * scale n q j)
    (hmom : ∀ j, 2 ≤ j → |μ[X ^ j]| ≤ K * scale n q j)
    (hc : μ[X] = 0) :
    |cumulant (r + 1) X μ| ≤ (K + 2 ^ r * (C * K)) * scale n q (r + 1) := by
  have hs := scale_pos hn hq (r + 1)
  -- each recursion term is at most `C(r,i) · (C·K) · scale(r+1)`
  have hterm : ∀ i ∈ Finset.range r,
      (r.choose i : ℝ) * |cumulant (i + 1) X μ| * |μ[X ^ (r - i)]|
        ≤ (r.choose i : ℝ) * ((C * K) * scale n q (r + 1)) := by
    intro i hi
    have hir : i < r := Finset.mem_range.mp hi
    have hch : (0 : ℝ) ≤ (r.choose i : ℝ) := by positivity
    rcases eq_or_ne i 0 with rfl | hi0
    · -- κ₁ = 0
      rw [cumulant_one_eq_zero_of_centered h hc]
      simp only [abs_zero, mul_zero, zero_mul]
      positivity
    rcases eq_or_ne i (r - 1) with rfl | hilast
    · -- E[X^1] = E[X] = 0
      have : r - (r - 1) = 1 := by omega
      rw [this]
      have h1 : |μ[X ^ 1]| = 0 := by simp [hc]
      rw [h1, mul_zero]
      positivity
    · -- both indices in [2, r], summing to r+1
      have h2i : 2 ≤ i + 1 := by omega
      have hik : 2 ≤ r - i := by omega
      have hle : i + 1 ≤ r := by omega
      have hsum : (i + 1) + (r - i) = r + 1 := by omega
      have := cumulant_moment_term_le (μ := μ) (X := X) hn hq hnq h2i hik hC hK
        (hIH _ h2i hle) (hmom _ hik)
      rw [hsum] at this
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left this hch
  calc |cumulant (r + 1) X μ|
      ≤ |μ[X ^ (r + 1)]| + ∑ i ∈ Finset.range r,
          (r.choose i : ℝ) * |cumulant (i + 1) X μ| * |μ[X ^ (r - i)]| :=
        abs_cumulant_succ_le h r
    _ ≤ K * scale n q (r + 1)
          + ∑ i ∈ Finset.range r, (r.choose i : ℝ) * ((C * K) * scale n q (r + 1)) :=
        add_le_add (hmom _ (by omega)) (Finset.sum_le_sum hterm)
    _ = K * scale n q (r + 1)
          + (∑ i ∈ Finset.range r, (r.choose i : ℝ)) * ((C * K) * scale n q (r + 1)) := by
        rw [Finset.sum_mul]
    _ ≤ K * scale n q (r + 1) + 2 ^ r * ((C * K) * scale n q (r + 1)) := by
        have hsumch : (∑ i ∈ Finset.range r, (r.choose i : ℝ)) ≤ 2 ^ r := by
          have : (∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ)) = 2 ^ r := by
            exact_mod_cast congrArg (Nat.cast : ℕ → ℝ) (Nat.sum_range_choose r)
          rw [Finset.sum_range_succ] at this
          have : (∑ i ∈ Finset.range r, (r.choose i : ℝ)) + 1 = 2 ^ r := by
            simpa using this
          linarith
        have hpos : (0 : ℝ) ≤ (C * K) * scale n q (r + 1) := by positivity
        nlinarith [hsumch, hpos]
    _ = (K + 2 ^ r * (C * K)) * scale n q (r + 1) := by ring

end AnisotropicLocalLaws.CumulantRecursion
