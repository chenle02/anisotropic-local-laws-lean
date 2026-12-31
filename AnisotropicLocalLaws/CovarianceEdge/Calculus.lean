import AnisotropicLocalLaws.CovarianceEdge.ChangeOfVariables

/-! # Derivatives of the covariance map

`kyF_hasDerivAt` and `kyF_hasDerivAt2` give derivatives away from the poles.
`kyX` is the covariance map in the reciprocal coordinate.
`kyX_hasDerivAt` and the subsequent identities give its first three derivatives.
-/

open Set Filter
open scoped Matrix Matrix.Norms.L2Operator BigOperators Topology

namespace AnisotropicLocalLaws

section Covariance
variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
  {p : ℕ} {hA : Aᵀ = A} {x : ℝ}

/-- The first derivative of the covariance map away from zero and its population poles. -/
theorem kyF_hasDerivAt (h0 : x ≠ 0) (hd : ∀ i, 1 + x * kyS p hA i ≠ 0) :
    HasDerivAt (kyF p hA)
      (1 / x ^ 2 - (p : ℝ)⁻¹ * ∑ i,
        kyS p hA i ^ 2 / (1 + x * kyS p hA i) ^ 2) x := by
  have hbase := (hasDerivAt_const x (-1 : ℝ)).div (hasDerivAt_id x) h0
  have hterm (i : Fin (Fintype.card n)) :
      HasDerivAt (fun t : ℝ => kyS p hA i / (1 + t * kyS p hA i))
        (-(kyS p hA i ^ 2 / (1 + x * kyS p hA i) ^ 2)) x := by
    have ht := (hasDerivAt_const x (kyS p hA i)).div
      (((hasDerivAt_id x).mul_const (kyS p hA i)).const_add 1) (hd i)
    refine ht.congr_deriv ?_
    dsimp
    ring
  have ht := hbase.add ((HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hterm i).const_mul (p : ℝ)⁻¹)
  refine ht.congr_deriv ?_
  simp only [id_eq, zero_mul, neg_mul, one_mul, zero_sub, neg_neg,
    Finset.sum_neg_distrib]
  ring

/-- The second derivative of the covariance map away from zero and its population poles. -/
theorem kyF_hasDerivAt2 (h0 : x ≠ 0) (hd : ∀ i, 1 + x * kyS p hA i ≠ 0) :
    HasDerivAt (deriv (kyF p hA))
      (-2 / x ^ 3 + 2 * (p : ℝ)⁻¹ * ∑ i,
        kyS p hA i ^ 3 / (1 + x * kyS p hA i) ^ 3) x := by
  have hev : deriv (kyF p hA) =ᶠ[𝓝 x] fun t =>
      1 / t ^ 2 - (p : ℝ)⁻¹ * ∑ i,
        kyS p hA i ^ 2 / (1 + t * kyS p hA i) ^ 2 := by
    have hv : ∀ᶠ t in 𝓝 x, t ≠ 0 ∧ ∀ i, 1 + t * kyS p hA i ≠ 0 := by
      have hz : ∀ᶠ t in 𝓝 x, t ≠ 0 := isOpen_ne.mem_nhds h0
      refine hz.and ?_
      refine eventually_all.mpr fun i => ?_
      exact (show ContinuousAt (fun t : ℝ => 1 + t * kyS p hA i) x by
        fun_prop).eventually_ne (hd i)
    filter_upwards [hv] with t ht using (kyF_hasDerivAt ht.1 ht.2).deriv
  have hbase : HasDerivAt (fun t : ℝ => 1 / t ^ 2) (-2 / x ^ 3) x := by
    have ht := (hasDerivAt_const x (1 : ℝ)).div ((hasDerivAt_id x).pow 2)
      (pow_ne_zero 2 h0)
    refine ht.congr_deriv ?_
    dsimp
    field_simp
    ring
  have hterm (i : Fin (Fintype.card n)) :
      HasDerivAt (fun t : ℝ => kyS p hA i ^ 2 / (1 + t * kyS p hA i) ^ 2)
        (-2 * kyS p hA i ^ 3 / (1 + x * kyS p hA i) ^ 3) x := by
    have ht := (hasDerivAt_const x (kyS p hA i ^ 2)).div
      ((((hasDerivAt_id x).mul_const (kyS p hA i)).const_add 1).pow 2)
      (pow_ne_zero 2 (hd i))
    refine ht.congr_deriv ?_
    dsimp
    field_simp
    ring
  have ht := hbase.sub ((HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hterm i).const_mul (p : ℝ)⁻¹)
  refine (ht.congr_deriv ?_).congr_of_eventuallyEq hev
  simp_rw [mul_div_assoc]
  rw [← Finset.mul_sum]
  ring

end Covariance

section Rational
variable {ι : Type*} [Fintype ι]

/-- The reciprocal covariance map `X(h) = h + p⁻¹ ∑ h sᵢ/(h - sᵢ)`. -/
noncomputable def kyX (p : ℕ) (s : ι → ℝ) (h : ℝ) : ℝ :=
  h + (p : ℝ)⁻¹ * ∑ i, h * s i / (h - s i)

noncomputable def kyD (p : ℕ) (s : ι → ℝ) (h : ℝ) : ℝ :=
  1 - (p : ℝ)⁻¹ * ∑ i, s i ^ 2 / (h - s i) ^ 2

noncomputable def kyDD (p : ℕ) (s : ι → ℝ) (h : ℝ) : ℝ :=
  2 * (p : ℝ)⁻¹ * ∑ i, s i ^ 2 / (h - s i) ^ 3

noncomputable def kyDDD (p : ℕ) (s : ι → ℝ) (h : ℝ) : ℝ :=
  -6 * (p : ℝ)⁻¹ * ∑ i, s i ^ 2 / (h - s i) ^ 4

variable {p : ℕ} {s : ι → ℝ} {h : ℝ}

/-- The first derivative of the reciprocal covariance map away from its poles. -/
theorem kyX_hasDerivAt (hs : ∀ i, h - s i ≠ 0) :
    HasDerivAt (kyX p s) (kyD p s h) h := by
  have ht (i : ι) : HasDerivAt (fun t : ℝ => t * s i / (t - s i))
      (-(s i ^ 2 / (h - s i) ^ 2)) h := by
    have hh := ((hasDerivAt_id h).mul_const (s i)).div
      ((hasDerivAt_id h).sub_const (s i)) (hs i)
    refine hh.congr_deriv ?_
    dsimp
    ring
  have hh := (hasDerivAt_id h).add ((HasDerivAt.fun_sum (u := Finset.univ) fun i _ => ht i).const_mul (p : ℝ)⁻¹)
  refine hh.congr_deriv ?_
  simp only [kyD, Finset.sum_neg_distrib]
  ring

theorem kyD_hasDerivAt (hs : ∀ i, h - s i ≠ 0) :
    HasDerivAt (kyD p s) (kyDD p s h) h := by
  have ht (i : ι) : HasDerivAt (fun t : ℝ => s i ^ 2 / (t - s i) ^ 2)
      (-2 * s i ^ 2 / (h - s i) ^ 3) h := by
    have hh := (hasDerivAt_const h (s i ^ 2)).div
      (((hasDerivAt_id h).sub_const (s i)).pow 2) (pow_ne_zero 2 (hs i))
    refine hh.congr_deriv ?_
    dsimp
    field_simp
    ring
  have hh := ((HasDerivAt.fun_sum (u := Finset.univ) fun i _ => ht i).const_mul (p : ℝ)⁻¹).const_sub 1
  refine hh.congr_deriv ?_
  dsimp only [kyDD]
  simp_rw [mul_div_assoc]
  rw [← Finset.mul_sum]
  ring

theorem kyDD_hasDerivAt (hs : ∀ i, h - s i ≠ 0) :
    HasDerivAt (kyDD p s) (kyDDD p s h) h := by
  have ht (i : ι) : HasDerivAt (fun t : ℝ => s i ^ 2 / (t - s i) ^ 3)
      (-3 * s i ^ 2 / (h - s i) ^ 4) h := by
    have hh := (hasDerivAt_const h (s i ^ 2)).div
      (((hasDerivAt_id h).sub_const (s i)).pow 3) (pow_ne_zero 3 (hs i))
    refine hh.congr_deriv ?_
    dsimp
    field_simp
    ring
  have hh := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => ht i).const_mul (2 * (p : ℝ)⁻¹)
  refine hh.congr_deriv ?_
  dsimp only [kyDDD]
  simp_rw [mul_div_assoc]
  rw [← Finset.mul_sum]
  ring

end Rational

end AnisotropicLocalLaws
