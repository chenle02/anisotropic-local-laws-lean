import AnisotropicLocalLaws.CovarianceEdge.ReciprocalDomain

/-! # Critical points in reciprocal coordinates

`ky_reciprocal_mem` puts a reciprocal parameter in the admissible domain.
`ky_chain_first` and `ky_chain_second` relate the derivatives in the two coordinates.
`ky_critical_reciprocal` preserves criticality and nonzero curvature.
-/

open Set Filter Metric
open scoped Matrix Matrix.Norms.L2Operator BigOperators Topology

namespace AnisotropicLocalLaws

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}

theorem ky_reciprocal_involution {x : ℝ} (hx : x ≠ 0) : -1 / (-1 / x) = x := by
  field_simp

theorem ky_reciprocal_mem {p : ℕ} (hp : 0 < p) (hA : Aᵀ = A) {x : ℝ}
    (hx : x ≠ 0) (hd : ∀ i, 1 + x * kyS p hA i ≠ 0) :
    -1 / x ∈ admD (0 : Matrix (Fin p) (Fin p) ℝ) A := by
  apply (ky_mem_admD_iff hp hA _).mpr
  refine ⟨div_ne_zero (by norm_num) hx, fun i he => hd i ?_⟩
  field_simp at he
  linarith

theorem ky_chain_first {p : ℕ} (hp : 0 < p) (hA : Aᵀ = A) {h : ℝ}
    (hh : h ∈ admD (0 : Matrix (Fin p) (Fin p) ℝ) A) :
    deriv (kyF p hA) (-1 / h) = h ^ 2 * kyD p (kyS p hA) h := by
  obtain ⟨h0, hd⟩ := ky_admissible hp hA hh
  have hx : -1 / h ≠ 0 := div_ne_zero (by norm_num) h0
  have hr : HasDerivAt (fun t : ℝ => -1 / t) (1 / h ^ 2) h := by
    refine ((hasDerivAt_const h (-1 : ℝ)).fun_div (hasDerivAt_id h) h0).congr_deriv ?_
    dsimp
    ring
  have hf := ((kyF_hasDerivAt hx hd).differentiableAt.hasDerivAt).comp h hr
  have ht : HasDerivAt (xtilde (0 : Matrix (Fin p) (Fin p) ℝ) A)
      (deriv (kyF p hA) (-1 / h) * (1 / h ^ 2)) h := by
    refine hf.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_admD (by simp) hA).mem_nhds hh] with t ht
    exact xtilde_eq_kyF hp hA ht
  have he := (ky_xtilde_hasDerivAt hp hA hh).unique ht
  have he' : kyD p (kyS p hA) h = deriv (kyF p hA) (-1 / h) / h ^ 2 := by
    simpa only [mul_one_div] using he
  have he'' := (eq_div_iff (pow_ne_zero 2 h0)).mp he'
  calc
    _ = kyD p (kyS p hA) h * h ^ 2 := he''.symm
    _ = _ := mul_comm _ _

/-- At an admissible critical point, the second derivatives satisfy
`f''(-1/h) = h⁴ X''(h)`. -/
theorem ky_chain_second {p : ℕ} (hp : 0 < p) (hA : Aᵀ = A) {h : ℝ}
    (hh : h ∈ admD (0 : Matrix (Fin p) (Fin p) ℝ) A)
    (hc : kyD p (kyS p hA) h = 0) :
    deriv (deriv (kyF p hA)) (-1 / h) = h ^ 4 * kyDD p (kyS p hA) h := by
  obtain ⟨h0, hd⟩ := ky_admissible hp hA hh
  have hs := ((ky_mem_admD_iff hp hA h).mp hh).2
  have hx : -1 / h ≠ 0 := div_ne_zero (by norm_num) h0
  have hr : HasDerivAt (fun t : ℝ => -1 / t) (1 / h ^ 2) h := by
    refine ((hasDerivAt_const h (-1 : ℝ)).fun_div (hasDerivAt_id h) h0).congr_deriv ?_
    dsimp
    ring
  have hf := ((kyF_hasDerivAt2 hx hd).differentiableAt.hasDerivAt).comp h hr
  have he : (fun t : ℝ => t ^ 2 * kyD p (kyS p hA) t) =ᶠ[𝓝 h]
      (fun t : ℝ => deriv (kyF p hA) (-1 / t)) := by
    filter_upwards [(isOpen_admD (by simp) hA).mem_nhds hh] with t ht
    exact (ky_chain_first hp hA ht).symm
  have hg : HasDerivAt (fun t : ℝ => t ^ 2 * kyD p (kyS p hA) t)
      (2 * h * kyD p (kyS p hA) h + h ^ 2 * kyDD p (kyS p hA) h) h := by
    refine (((hasDerivAt_pow 2 h).mul (kyD_hasDerivAt hs)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fun _ => rfl))).congr_deriv ?_
    norm_num
  have eq := hg.unique (hf.congr_of_eventuallyEq he)
  have eq' : h ^ 2 * kyDD p (kyS p hA) h =
      deriv (deriv (kyF p hA)) (-1 / h) / h ^ 2 := by
    simpa only [id_eq, hc, mul_zero, zero_add, mul_one_div] using eq
  have eq'' := (eq_div_iff (pow_ne_zero 2 h0)).mp eq'
  calc
    _ = (h ^ 2 * kyDD p (kyS p hA) h) * h ^ 2 := eq''.symm
    _ = _ := by ring

theorem ky_critical_reciprocal {p : ℕ} (hp : 0 < p) (hA : Aᵀ = A) {τ x a : ℝ}
    (H : KYEdge p hA τ x a) :
    -1 / x ∈ admD (0 : Matrix (Fin p) (Fin p) ℝ) A ∧
      kyD p (kyS p hA) (-1 / x) = 0 ∧ kyDD p (kyS p hA) (-1 / x) ≠ 0 := by
  have hh := ky_reciprocal_mem hp hA H.nonzero H.admissible
  have h0 : -1 / x ≠ 0 := div_ne_zero (by norm_num) H.nonzero
  have hc := ky_chain_first hp hA hh
  rw [ky_reciprocal_involution H.nonzero, H.crit] at hc
  have hcrit : kyD p (kyS p hA) (-1 / x) = 0 :=
    (mul_eq_zero.mp hc.symm).resolve_left (pow_ne_zero 2 h0)
  refine ⟨hh, hcrit, fun he => H.nondegenerate ?_⟩
  have hdd := ky_chain_second hp hA hh hcrit
  simpa only [ky_reciprocal_involution H.nonzero, he, mul_zero] using hdd

end AnisotropicLocalLaws
