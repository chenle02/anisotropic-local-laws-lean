import AnisotropicLocalLaws.Dyson.CompactDecomposition
import AnisotropicLocalLaws.Eigenvalues.AtomInput

/-! # Eigenvalue formulas and finite intervals of positive derivative

`xEig` and `xEigD` give the real Dyson map and its derivative in spectral coordinates.
`RatFun` describes functions given by rational expressions away from finitely many points.
`domPlus_pieces` proves that the admissible positive-derivative domain is a finite
union of intervals using finiteness of the poles and derivative zeros.
-/

open Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

open TraceFunctional (pbTrace)

section Scalar
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- `x(h)` by eigenvalues. -/
noncomputable def xEig (N : ℝ) (v : ι → ℝ) (d : κ → ℝ) (h : ℝ) : ℝ :=
  h + N⁻¹ * ∑ i, d i * (1 + d i * pbTrace N v h)⁻¹

/-- `x'(h)` by eigenvalues. -/
noncomputable def xEigD (N : ℝ) (v : ι → ℝ) (d : κ → ℝ) (h : ℝ) : ℝ :=
  1 - (N⁻¹ * ∑ i, (d i * (1 + d i * pbTrace N v h)⁻¹) ^ 2) * (N⁻¹ * ∑ j, ((v j - h)⁻¹) ^ 2)

theorem pbTrace_hasDerivAt (N : ℝ) (v : ι → ℝ) {h : ℝ} (hv : ∀ j, v j ≠ h) :
    HasDerivAt (pbTrace N v) (N⁻¹ * ∑ j, ((v j - h)⁻¹) ^ 2) h := by
  unfold pbTrace
  refine (HasDerivAt.fun_sum fun j _ => ?_).const_mul _
  refine (((hasDerivAt_id h).const_sub (v j)).fun_inv (sub_ne_zero.mpr (hv j))).congr_deriv ?_
  simp

theorem xEig_hasDerivAt (N : ℝ) (v : ι → ℝ) (d : κ → ℝ) {h : ℝ} (hv : ∀ j, v j ≠ h)
    (hd : ∀ i, 1 + d i * pbTrace N v h ≠ 0) : HasDerivAt (xEig N v d) (xEigD N v d h) h := by
  have h1 := pbTrace_hasDerivAt N v hv
  set P := N⁻¹ * ∑ j, ((v j - h)⁻¹) ^ 2 with hP
  have h2 : ∀ i, HasDerivAt (fun t => d i * (1 + d i * pbTrace N v t)⁻¹)
      (-((d i * (1 + d i * pbTrace N v h)⁻¹) ^ 2 * P)) h := fun i => by
    refine ((((h1.const_mul (d i)).const_add 1).fun_inv (hd i)).const_mul (d i)).congr_deriv ?_
    rw [div_eq_mul_inv, mul_pow, inv_pow]; ring
  refine ((hasDerivAt_id h).add
    ((HasDerivAt.fun_sum fun i _ => h2 i).const_mul N⁻¹)).congr_deriv ?_
  rw [xEigD, ← hP, Finset.sum_neg_distrib, ← Finset.sum_mul]; ring

/-! ### Rational functions -/

/-- `f` agrees with a quotient of two polynomials off the zeros of the denominator. -/
def RatFun (f : ℝ → ℝ) : Prop :=
  ∃ P Q : Polynomial ℝ, Q ≠ 0 ∧ ∀ h, Q.eval h ≠ 0 → f h = P.eval h / Q.eval h

theorem RatFun.const (c : ℝ) : RatFun fun _ => c := ⟨.C c, 1, one_ne_zero, fun h _ => by simp⟩

theorem RatFun.const_sub (a : ℝ) : RatFun fun h => a - h :=
  ⟨.C a - .X, 1, one_ne_zero, fun h _ => by simp⟩

theorem RatFun.add {f g : ℝ → ℝ} (hf : RatFun f) (hg : RatFun g) : RatFun fun h => f h + g h := by
  obtain ⟨P, Q, hQ, h1⟩ := hf
  obtain ⟨P', Q', hQ', h2⟩ := hg
  refine ⟨P * Q' + Q * P', Q * Q', mul_ne_zero hQ hQ', fun h hh => ?_⟩
  rw [Polynomial.eval_mul] at hh
  beta_reduce
  rw [h1 h (left_ne_zero_of_mul hh), h2 h (right_ne_zero_of_mul hh),
    div_add_div _ _ (left_ne_zero_of_mul hh) (right_ne_zero_of_mul hh)]
  simp

theorem RatFun.mul {f g : ℝ → ℝ} (hf : RatFun f) (hg : RatFun g) : RatFun fun h => f h * g h := by
  obtain ⟨P, Q, hQ, h1⟩ := hf
  obtain ⟨P', Q', hQ', h2⟩ := hg
  refine ⟨P * P', Q * Q', mul_ne_zero hQ hQ', fun h hh => ?_⟩
  rw [Polynomial.eval_mul] at hh
  beta_reduce
  rw [h1 h (left_ne_zero_of_mul hh), h2 h (right_ne_zero_of_mul hh), div_mul_div_comm]
  simp

theorem RatFun.inv {f : ℝ → ℝ} (hf : RatFun f) : RatFun fun h => (f h)⁻¹ := by
  obtain ⟨P, Q, hQ, h1⟩ := hf
  by_cases hP : P = 0
  · refine ⟨0, Q, hQ, fun h hh => ?_⟩
    beta_reduce
    rw [h1 h hh, hP]; simp
  · refine ⟨Q * Q, P * Q, mul_ne_zero hP hQ, fun h hh => ?_⟩
    rw [Polynomial.eval_mul] at hh
    beta_reduce
    rw [h1 h (right_ne_zero_of_mul hh), inv_div, Polynomial.eval_mul, Polynomial.eval_mul,
      mul_div_mul_right _ _ (right_ne_zero_of_mul hh)]

theorem RatFun.sum {σ : Type*} (s : Finset σ) {f : σ → ℝ → ℝ} (hf : ∀ i, RatFun (f i)) :
    RatFun fun h => ∑ i ∈ s, f i h := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using RatFun.const 0
  | insert a s ha ih => simpa only [Finset.sum_insert ha] using (hf a).add ih

/-- A rational function that tends to a nonzero limit at infinity has finitely many zeros. -/
theorem RatFun.finite_zeros {f : ℝ → ℝ} (hf : RatFun f) {c : ℝ} (hc : c ≠ 0)
    (hlim : Tendsto f atTop (𝓝 c)) : {h | f h = 0}.Finite := by
  obtain ⟨P, Q, hQ, h1⟩ := hf
  have fin : ∀ R : Polynomial ℝ, R ≠ 0 → {h | R.eval h = 0}.Finite := fun R hR =>
    (R.roots.toFinset.finite_toSet).subset fun h hh => by
      simpa [Polynomial.mem_roots hR] using hh
  have hP : P ≠ 0 := by
    rintro rfl
    have e1 : ∀ᶠ h in atTop, Q.eval h ≠ 0 := by
      obtain ⟨M, hM⟩ := (fin Q hQ).bddAbove
      filter_upwards [eventually_gt_atTop M] with h hh h0
      exact absurd (hM h0) (not_le.mpr hh)
    have e2 : ∀ᶠ h in atTop, f h ≠ 0 := hlim.eventually_ne hc
    obtain ⟨h, h2, h3⟩ := (e1.and e2).exists
    exact h3 (by rw [h1 h h2]; simp)
  refine ((fin Q hQ).union (fin P hP)).subset fun h hh => ?_
  by_cases hq : Q.eval h = 0
  · exact Or.inl hq
  · refine Or.inr ?_
    have hh' : f h = 0 := hh
    rw [h1 h hq, div_eq_zero_iff] at hh'
    exact hh'.resolve_right hq

theorem ratFun_pbTrace (N : ℝ) (v : ι → ℝ) : RatFun (pbTrace N v) := by
  unfold pbTrace
  refine (RatFun.const _).mul (RatFun.sum _ fun j => (RatFun.const_sub (v j)).inv)

theorem ratFun_one_add (N : ℝ) (v : ι → ℝ) (a : ℝ) : RatFun fun h => 1 + a * pbTrace N v h :=
  (RatFun.const 1).add ((RatFun.const a).mul (ratFun_pbTrace N v))

/-- **`x'` is a rational function.** -/
theorem ratFun_xEigD (N : ℝ) (v : ι → ℝ) (d : κ → ℝ) : RatFun (xEigD N v d) := by
  have h1 : RatFun fun h => N⁻¹ * ∑ i, (d i * (1 + d i * pbTrace N v h)⁻¹) ^ 2 := by
    refine (RatFun.const _).mul (RatFun.sum _ fun i => ?_)
    have := (RatFun.const (d i)).mul (ratFun_one_add N v (d i)).inv
    simpa only [pow_two] using this.mul this
  have h2 : RatFun fun h => N⁻¹ * ∑ j, ((v j - h)⁻¹) ^ 2 := by
    refine (RatFun.const _).mul (RatFun.sum _ fun j => ?_)
    have h3 : RatFun fun h => (v j - h)⁻¹ := (RatFun.const_sub (v j)).inv
    simpa only [pow_two] using h3.mul h3
  have h4 := (RatFun.const 1).add ((RatFun.const (-1)).mul (h1.mul h2))
  have e : xEigD N v d = fun h => 1 + -1 * ((N⁻¹ * ∑ i, (d i * (1 + d i * pbTrace N v h)⁻¹) ^ 2) *
      (N⁻¹ * ∑ j, ((v j - h)⁻¹) ^ 2)) := by
    funext h; rw [xEigD]; ring
  rw [e]; exact h4

theorem tendsto_inv_sub_atTop (a : ℝ) : Tendsto (fun h : ℝ => (a - h)⁻¹) atTop (𝓝 0) :=
  (tendsto_atBot_add_const_left atTop a tendsto_neg_atTop_atBot).inv_tendsto_atBot

theorem tendsto_pbTrace_atTop (N : ℝ) (v : ι → ℝ) : Tendsto (pbTrace N v) atTop (𝓝 0) := by
  have h := (tendsto_finsetSum Finset.univ fun j _ => tendsto_inv_sub_atTop (v j)).const_mul N⁻¹
  rw [Finset.sum_const_zero, mul_zero] at h
  exact h

theorem tendsto_one_add_atTop (N : ℝ) (v : ι → ℝ) (a : ℝ) :
    Tendsto (fun h => 1 + a * pbTrace N v h) atTop (𝓝 1) := by
  simpa using ((tendsto_pbTrace_atTop N v).const_mul a).const_add 1

/-- **`x'` tends to `1` at infinity**, so it is not the zero function. -/
theorem tendsto_xEigD_atTop (N : ℝ) (v : ι → ℝ) (d : κ → ℝ) :
    Tendsto (xEigD N v d) atTop (𝓝 1) := by
  have h1 := (tendsto_finsetSum Finset.univ fun i _ =>
    (((tendsto_one_add_atTop N v (d i)).inv₀ one_ne_zero).const_mul (d i)).pow 2).const_mul N⁻¹
  have h2 := (tendsto_finsetSum Finset.univ fun j _ =>
    (tendsto_inv_sub_atTop (v j)).pow 2).const_mul N⁻¹
  have h3 := (h1.mul h2).const_sub 1
  have e : (1 : ℝ) - (N⁻¹ * ∑ i, (d i * (1 : ℝ)⁻¹) ^ 2) * (N⁻¹ * ∑ _j : ι, (0 : ℝ) ^ 2) = 1 := by
    simp
  rw [e] at h3
  exact h3

/-- The poles of `m̃`, the zeros of the `1 + a_i m̃`, and the zeros of `x'`. -/
def suppBad (N : ℝ) (v : ι → ℝ) (d : κ → ℝ) : Set ℝ :=
  Set.range v ∪ (⋃ i, {h | 1 + d i * pbTrace N v h = 0}) ∪ {h | xEigD N v d h = 0}

/-- The spectral values, self-energy denominator zeros, and derivative zeros form a finite set. -/
theorem finite_suppBad (N : ℝ) (v : ι → ℝ) (d : κ → ℝ) : (suppBad N v d).Finite :=
  ((Set.finite_range v).union (Set.finite_iUnion fun i =>
    (ratFun_one_add N v (d i)).finite_zeros one_ne_zero (tendsto_one_add_atTop N v (d i)))).union
    ((ratFun_xEigD N v d).finite_zeros one_ne_zero (tendsto_xEigD_atTop N v d))

theorem continuousAt_xEigD {N : ℝ} {v : ι → ℝ} {d : κ → ℝ} {h : ℝ} (hv : ∀ j, v j ≠ h)
    (hd : ∀ i, 1 + d i * pbTrace N v h ≠ 0) : ContinuousAt (xEigD N v d) h := by
  have h1 := (pbTrace_hasDerivAt N v hv).continuousAt
  have h2 : ContinuousAt (fun h => N⁻¹ * ∑ i, (d i * (1 + d i * pbTrace N v h)⁻¹) ^ 2) h :=
    continuousAt_const.mul (tendsto_finsetSum _ fun i _ =>
      ((continuousAt_const.mul ((continuousAt_const.add (continuousAt_const.mul h1)).inv₀
        (hd i))).pow 2))
  have h3 : ContinuousAt (fun h => N⁻¹ * ∑ j, ((v j - h)⁻¹) ^ 2) h :=
    continuousAt_const.mul (tendsto_finsetSum _ fun j _ =>
      ((continuousAt_const.sub continuousAt_id).inv₀ (sub_ne_zero.mpr (hv j))).pow 2)
  exact continuousAt_const.sub (h2.mul h3)

theorem notMem_suppBad {N : ℝ} {v : ι → ℝ} {d : κ → ℝ} {h : ℝ} (hh : h ∉ suppBad N v d) :
    (∀ j, v j ≠ h) ∧ (∀ i, 1 + d i * pbTrace N v h ≠ 0) ∧ xEigD N v d h ≠ 0 := by
  simp only [suppBad, mem_union, mem_range, mem_iUnion, mem_ofPred_eq, not_or, not_exists] at hh
  exact ⟨hh.1.1, hh.1.2, hh.2⟩

/-- On an interval avoiding the spectral values and denominator and derivative zeros,
the subset where the derivative is positive is an interval. -/
theorem ordConnected_pos {N : ℝ} {v : ι → ℝ} {d : κ → ℝ} {C : Set ℝ} (hC : C.OrdConnected)
    (hb : ∀ h ∈ C, h ∉ suppBad N v d) : (C ∩ {h | 0 < xEigD N v d h}).OrdConnected := by
  refine ⟨fun a ha b hb' c hc => ?_⟩
  have hab : Icc a c ⊆ C := fun t ht => hC.out ha.1 hb'.1 ⟨ht.1, ht.2.trans hc.2⟩
  refine ⟨hab (right_mem_Icc.mpr hc.1), ?_⟩
  by_contra hcon
  have hcont : ContinuousOn (xEigD N v d) (Icc a c) := fun t ht => by
    obtain ⟨h1, h2, -⟩ := notMem_suppBad (hb t (hab ht))
    exact (continuousAt_xEigD h1 h2).continuousWithinAt
  obtain ⟨t, ht, h0⟩ := intermediate_value_Icc' hc.1 hcont ⟨not_lt.mp hcon, ha.2.le⟩
  exact (notMem_suppBad (hb t (hab ht))).2.2 h0

end Scalar

section Matrix
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ}

/-- `𝒟` by eigenvalues. -/
theorem mem_admD_iff_eig (hB : (cx B).IsHermitian) (hA : (cx A).IsHermitian) {h : ℝ} :
    h ∈ admD B A ↔ (∀ j, hB.eigenvalues j ≠ h) ∧
      ∀ i, 1 + hA.eigenvalues i * pbTrace (Fintype.card n : ℝ) hB.eigenvalues h ≠ 0 := by
  have e : h ∉ spectrum ℝ B ↔ ∀ j, hB.eigenvalues j ≠ h := by
    rw [mem_spectrum_iff_eig hB, not_exists]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨e.mp h1, fun i => ?_⟩
    rw [← mtilde_eq_pbTrace hB h1]
    exact one_add_eig_ne hA h2 i
  · rintro ⟨h1, h2⟩
    have h1' := e.mpr h1
    refine ⟨h1', ?_⟩
    rw [← mtilde_eq_pbTrace hB h1'] at h2
    set u := mtilde n B h
    by_cases hu : u = 0
    · rw [hu]; simp
    · have h3 : -u⁻¹ ∉ spectrum ℝ A := by
        rw [mem_spectrum_iff_eig hA]
        rintro ⟨i, hi⟩
        exact h2 i (by rw [hi]; field_simp; ring)
      have h4 := isUnit_shift_real h3
      have h5 : 1 + u • A = u • (A - (-u⁻¹) • (1 : Matrix n n ℝ)) := by
        rw [smul_sub, smul_smul, mul_neg, mul_inv_cancel₀ hu, neg_one_smul]; abel
      rw [h5, Matrix.det_smul]
      exact mul_ne_zero (pow_ne_zero _ hu)
        (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp h4))

/-- `x(h)` by eigenvalues, on `𝒟`. -/
theorem xReal_eq_xEig (hB : (cx B).IsHermitian) (hA : (cx A).IsHermitian) {h : ℝ}
    (hh : h ∈ admD B A) :
    xReal B A h = xEig (Fintype.card n : ℝ) hB.eigenvalues hA.eigenvalues h := by
  have h1 := mtilde_eq_pbTrace (n := n) hB hh.1
  have h2 := ((mem_admD_iff_eig hB hA).mp hh).2
  rw [← h1] at h2
  have h3 := phi_ofReal A (mtilde n B h)
  rw [phi_eq_cQA_of_ne hA (fun i => by exact_mod_cast h2 i), EdgeCoefficients.cQA] at h3
  have h4 : phiReal A (mtilde n B h) =
      (Fintype.card n : ℝ)⁻¹ * ∑ i, hA.eigenvalues i / (1 + hA.eigenvalues i * mtilde n B h) := by
    exact_mod_cast h3.symm
  rw [xReal, h4, xEig, h1]
  simp only [div_eq_mul_inv]

theorem admD_eventually (hB : (cx B).IsHermitian) (hA : (cx A).IsHermitian) {h : ℝ}
    (hh : h ∈ admD B A) : ∀ᶠ t in 𝓝 h, t ∈ admD B A := by
  obtain ⟨h1, h2⟩ := (mem_admD_iff_eig hB hA).mp hh
  have hc := (pbTrace_hasDerivAt (Fintype.card n : ℝ) hB.eigenvalues h1).continuousAt
  have e1 : ∀ᶠ t in 𝓝 h, ∀ j, hB.eigenvalues j ≠ t :=
    eventually_all.mpr fun j => (continuousAt_id.eventually_ne (h1 j).symm).mono fun _ ht => ht.symm
  have e2 : ∀ᶠ t in 𝓝 h, ∀ i,
      1 + hA.eigenvalues i * pbTrace (Fintype.card n : ℝ) hB.eigenvalues t ≠ 0 :=
    eventually_all.mpr fun i =>
      (continuousAt_const.add (continuousAt_const.mul hc)).eventually_ne (h2 i)
  filter_upwards [e1, e2] with t h3 h4 using (mem_admD_iff_eig hB hA).mpr ⟨h3, h4⟩

/-- `x'(h)` by eigenvalues, on `𝒟`. -/
theorem xReal_hasDerivAt_eig (hB : (cx B).IsHermitian) (hA : (cx A).IsHermitian) {h : ℝ}
    (hh : h ∈ admD B A) : HasDerivAt (xReal B A)
      (xEigD (Fintype.card n : ℝ) hB.eigenvalues hA.eigenvalues h) h := by
  obtain ⟨h1, h2⟩ := (mem_admD_iff_eig hB hA).mp hh
  exact (xEig_hasDerivAt _ _ _ h1 h2).congr_of_eventuallyEq
    ((admD_eventually hB hA hh).mono fun t ht => xReal_eq_xEig hB hA ht)

theorem mem_domPlus_iff_eig (hB : (cx B).IsHermitian) (hA : (cx A).IsHermitian) {h : ℝ} :
    h ∈ DomPlus B A ↔ h ∈ admD B A ∧
      0 < xEigD (Fintype.card n : ℝ) hB.eigenvalues hA.eigenvalues h :=
  and_congr_right fun hh => by rw [(xReal_hasDerivAt_eig hB hA hh).deriv]

/-- **`𝒟₊` is a finite union of intervals.** -/
theorem domPlus_pieces (hB : Bᵀ = B) (hA : Aᵀ = A) :
    ∃ (κ : Type) (_ : Finite κ) (K : κ → Set ℝ), (∀ i, (K i).OrdConnected) ∧
      DomPlus B A = ⋃ i, K i := by
  have hBh : (cx B).IsHermitian := real_symmetric_matrix_hermitian B hB
  have hAh : (cx A).IsHermitian := real_symmetric_matrix_hermitian A hA
  have hfin := finite_suppBad (Fintype.card n : ℝ) hBh.eigenvalues hAh.eigenvalues
  set Z := hfin.toFinset with hZ
  have hZm : ∀ h, h ∈ Z ↔ h ∈ suppBad (Fintype.card n : ℝ) hBh.eigenvalues hAh.eigenvalues :=
    fun h => by simp [hZ]
  refine ⟨Z.powerset, inferInstance, fun T => cellOf Z T ∩
    {h | 0 < xEigD (Fintype.card n : ℝ) hBh.eigenvalues hAh.eigenvalues h}, fun T =>
    ordConnected_pos (cellOf_ordConnected Z T) fun h hh hb => hh.1 ((hZm h).mpr hb), ?_⟩
  ext h
  rw [mem_domPlus_iff_eig hBh hAh, mem_iUnion]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨h3, h4⟩ := (mem_admD_iff_eig hBh hAh).mp h1
    have hh : h ∉ Z := by
      rw [hZm]
      simp only [suppBad, mem_union, mem_range, mem_iUnion, mem_ofPred_eq, not_or, not_exists]
      exact ⟨⟨h3, h4⟩, h2.ne'⟩
    exact ⟨⟨_, (mem_cellOf Z hh).2⟩, (mem_cellOf Z hh).1, h2⟩
  · rintro ⟨T, h1, h2⟩
    obtain ⟨h3, h4, -⟩ := notMem_suppBad fun hb => h1.1 ((hZm h).mpr hb)
    exact ⟨(mem_admD_iff_eig hBh hAh).mpr ⟨h3, h4⟩, h2⟩

end Matrix

end AnisotropicLocalLaws
