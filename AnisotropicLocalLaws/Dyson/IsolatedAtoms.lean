import AnisotropicLocalLaws.Dyson.AtomMass
import AnisotropicLocalLaws.Dyson.GapImage

/-! # Atoms are isolated in the deterministic support

`tendsto_xEigD_atom` computes the limiting derivative from multiplicity and nonzero rank.
`mem_domPlus_near_atom` puts a punctured neighborhood of an atom in the positive-derivative domain.
`tendsto_xReal_atom` gives the limiting image of its parameter.
`atom_isolated` proves that every atom is isolated in the support.
-/

open MeasureTheory Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

open TraceFunctional (pbTrace)

section Scalar
variable {ι κ : Type*} [Fintype ι] [Fintype κ] {N γ : ℝ} {v : ι → ℝ} {d : κ → ℝ}

theorem tendsto_sub_atom (γ : ℝ) : Tendsto (fun h : ℝ => h - γ) (𝓝[≠] γ) (𝓝 0) := by
  have h : Tendsto (fun h : ℝ => h - γ) (𝓝 γ) (𝓝 (γ - γ)) := tendsto_id.sub_const γ
  rw [sub_self] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- `(h - γ)/(b - h) → -1` if `b = γ`, and `→ 0` if not. -/
theorem tendsto_shift_mul_inv (b γ : ℝ) :
    Tendsto (fun h : ℝ => (h - γ) * (b - h)⁻¹) (𝓝[≠] γ) (𝓝 (if b = γ then -1 else 0)) := by
  by_cases hb : b = γ
  · rw [ite_eq_left hb, hb]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have h1 : h - γ ≠ 0 := sub_ne_zero.mpr hh
    rw [← neg_sub h γ, inv_neg, mul_neg, mul_inv_cancel₀ h1]
  · rw [ite_eq_right hb]
    have h1 : Tendsto (fun h : ℝ => (b - h)⁻¹) (𝓝[≠] γ) (𝓝 (b - γ)⁻¹) :=
      ((tendsto_const_nhds.sub tendsto_id).inv₀ (sub_ne_zero.mpr hb)).mono_left nhdsWithin_le_nhds
    simpa using (tendsto_sub_atom γ).mul h1

/-- `(h - γ) m̃(h) → -k/N`, `k` the multiplicity of `γ`. -/
theorem tendsto_shift_mul_pbTrace (N γ : ℝ) (v : ι → ℝ) :
    Tendsto (fun h => (h - γ) * pbTrace N v h) (𝓝[≠] γ)
      (𝓝 (-(N⁻¹ * (Finset.univ.filter fun j => v j = γ).card))) := by
  have h1 := (tendsto_finsetSum Finset.univ fun j _ => tendsto_shift_mul_inv (v j) γ).const_mul N⁻¹
  have e : N⁻¹ * ∑ j, (if v j = γ then (-1 : ℝ) else 0) =
      -(N⁻¹ * (Finset.univ.filter fun j => v j = γ).card) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
  rw [e] at h1
  refine h1.congr fun h => ?_
  rw [pbTrace, ← Finset.mul_sum]; ring

/-- `a ((h - γ)(1 + a m̃(h)))⁻¹`, the term `a/(1 + a m̃(h))` divided by `h - γ`. -/
noncomputable def gTerm (N : ℝ) (v : ι → ℝ) (γ a h : ℝ) : ℝ :=
  a * ((h - γ) * (1 + a * pbTrace N v h))⁻¹

theorem gTerm_mul {a h : ℝ} (hh : h ≠ γ) :
    (h - γ) * gTerm N v γ a h = a * (1 + a * pbTrace N v h)⁻¹ := by
  have h1 : h - γ ≠ 0 := sub_ne_zero.mpr hh
  rw [gTerm, mul_inv]
  field_simp

theorem tendsto_shift_one_add (N γ a : ℝ) (v : ι → ℝ) :
    Tendsto (fun h => (h - γ) * (1 + a * pbTrace N v h)) (𝓝[≠] γ)
      (𝓝 (a * -(N⁻¹ * (Finset.univ.filter fun j => v j = γ).card))) := by
  have h1 := (tendsto_sub_atom γ).add ((tendsto_shift_mul_pbTrace N γ v).const_mul a)
  rw [zero_add] at h1
  exact h1.congr fun h => by ring

theorem tendsto_gTerm {k : ℝ} (hk : N⁻¹ * (Finset.univ.filter fun j => v j = γ).card = k)
    (hk0 : k ≠ 0) (a : ℝ) :
    Tendsto (gTerm N v γ a) (𝓝[≠] γ) (𝓝 (if a ≠ 0 then (-k)⁻¹ else 0)) := by
  by_cases ha : a = 0
  · have e : gTerm N v γ a = fun _ => 0 := by funext h; simp [gTerm, ha]
    rw [e, ite_eq_right (not_not.mpr ha)]
    exact tendsto_const_nhds
  · rw [ite_eq_left ha]
    have h1 := tendsto_shift_one_add N γ a v
    rw [hk] at h1
    have h2 := (h1.inv₀ (mul_ne_zero ha (neg_ne_zero.mpr hk0))).const_mul a
    have e : a * (a * -k)⁻¹ = (-k)⁻¹ := by rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
    rw [e] at h2
    exact h2

/-- `x(h) → γ` as `h → γ`. -/
theorem tendsto_xEig_atom (hN : 0 < N) (hk : 0 < (Finset.univ.filter fun j => v j = γ).card)
    (d : κ → ℝ) : Tendsto (xEig N v d) (𝓝[≠] γ) (𝓝 γ) := by
  have hk1 : (0 : ℝ) < (Finset.univ.filter fun j => v j = γ).card := by exact_mod_cast hk
  have h1 := (tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_gTerm (N := N) rfl (mul_pos (inv_pos.mpr hN) hk1).ne' (d i)).const_mul N⁻¹
  have h2 := (tendsto_id.mono_left nhdsWithin_le_nhds).add ((tendsto_sub_atom γ).mul h1)
  rw [zero_mul, add_zero] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [xEig, ← Finset.sum_congr rfl fun i _ => gTerm_mul hh, ← Finset.mul_sum]
  simp only [id]
  ring

/-- **`x'(h) → 1 - r/k`** as `h → γ`: `k` is the multiplicity of `γ` in `v` and `r` the number of
nonzero `d_i`. -/
theorem tendsto_xEigD_atom (hN : 0 < N) (hk : 0 < (Finset.univ.filter fun j => v j = γ).card)
    (d : κ → ℝ) : Tendsto (xEigD N v d) (𝓝[≠] γ)
      (𝓝 (1 - ((Finset.univ.filter fun i => d i ≠ 0).card : ℝ) /
        (Finset.univ.filter fun j => v j = γ).card)) := by
  set k := (Finset.univ.filter fun j => v j = γ).card with hkd
  have hk1 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 := (tendsto_finsetSum Finset.univ fun i _ =>
    (tendsto_gTerm (N := N) (v := v) (γ := γ) rfl (mul_pos (inv_pos.mpr hN) hk1).ne'
      (d i)).pow 2).const_mul N⁻¹
  have h2 := (tendsto_finsetSum Finset.univ fun j _ =>
    (tendsto_shift_mul_inv (v j) γ).pow 2).const_mul N⁻¹
  have h3 := (h1.mul h2).const_sub 1
  have e1 : ∑ i, (if d i ≠ 0 then (-(N⁻¹ * (k : ℝ)))⁻¹ else 0) ^ 2 =
      ((Finset.univ.filter fun i => d i ≠ 0).card : ℝ) * ((-(N⁻¹ * (k : ℝ)))⁻¹) ^ 2 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  have e2 : ∑ j, (if v j = γ then (-1 : ℝ) else 0) ^ 2 = k := by
    rw [hkd, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  have e3 : 1 - N⁻¹ * (((Finset.univ.filter fun i => d i ≠ 0).card : ℝ) *
      ((-(N⁻¹ * (k : ℝ)))⁻¹) ^ 2) * (N⁻¹ * k) =
      1 - ((Finset.univ.filter fun i => d i ≠ 0).card : ℝ) / k := by
    field_simp
  rw [e1, e2, e3] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have h4 : (h - γ) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hh)
  have a1 : ∑ i, (d i * (1 + d i * pbTrace N v h)⁻¹) ^ 2 =
      (h - γ) ^ 2 * ∑ i, gTerm N v γ (d i) h ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← gTerm_mul hh, mul_pow]
  have a2 : ∑ j, ((h - γ) * (v j - h)⁻¹) ^ 2 = (h - γ) ^ 2 * ∑ j, ((v j - h)⁻¹) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_pow]
  rw [xEigD, a1, a2]
  ring

/-- Near `γ`, `h ≠ γ`, there is no `v_j` and no zero of `1 + d_i m̃`. -/
theorem eventually_adm_atom (hN : 0 < N) (hk : 0 < (Finset.univ.filter fun j => v j = γ).card)
    (d : κ → ℝ) : ∀ᶠ h in 𝓝[≠] γ, (∀ j, v j ≠ h) ∧ ∀ i, 1 + d i * pbTrace N v h ≠ 0 := by
  have hk1 : (0 : ℝ) < (Finset.univ.filter fun j => v j = γ).card := by exact_mod_cast hk
  refine Filter.Eventually.and (eventually_all.mpr fun j => ?_) (eventually_all.mpr fun i => ?_)
  · by_cases hj : v j = γ
    · filter_upwards [self_mem_nhdsWithin] with h hh h0
      exact hh (h0 ▸ hj)
    · exact ((continuousAt_id.eventually_ne (Ne.symm hj)).mono
        fun _ ht => Ne.symm ht).filter_mono nhdsWithin_le_nhds
  · by_cases hi : d i = 0
    · exact Eventually.of_forall fun h => by simp [hi]
    · have h1 := (tendsto_shift_one_add N γ (d i) v).eventually_ne
        (mul_ne_zero hi (neg_ne_zero.mpr (mul_pos (inv_pos.mpr hN) hk1).ne'))
      exact h1.mono fun h hh => right_ne_zero_of_mul hh

end Scalar

section Matrix
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ} [Nonempty n] {γ : ℝ}

/-- If the multiplicity of γ in B exceeds the rank of A, a punctured interval
around γ lies in the positive-derivative admissible domain. -/
theorem mem_domPlus_near_atom (hB : Bᵀ = B) (hA : Aᵀ = A) (h : A.rank < kerDim B γ) :
    ∃ ε > 0, Ioo (γ - ε) (γ + ε) \ {γ} ⊆ DomPlus B A := by
  have hBh : (cx B).IsHermitian := real_symmetric_matrix_hermitian B hB
  have hAh : (cx A).IsHermitian := real_symmetric_matrix_hermitian A hA
  have hn : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hk := lss_card_eig hB hBh γ
  have hk0 : 0 < (Finset.univ.filter fun j => hBh.eigenvalues j = γ).card := by
    rw [hk]; exact (Nat.zero_le _).trans_lt h
  have hk1 : (0 : ℝ) < kerDim B γ := by exact_mod_cast (Nat.zero_le _).trans_lt h
  have h1 := tendsto_xEigD_atom hn hk0 hAh.eigenvalues
  rw [hk, card_eig_ne_zero hA hAh] at h1
  have h2 : 0 < 1 - (A.rank : ℝ) / kerDim B γ := by
    rw [sub_pos, div_lt_one hk1]; exact_mod_cast h
  have h3 := (h1.eventually_const_lt h2).and (eventually_adm_atom hn hk0 hAh.eigenvalues)
  rw [eventually_nhdsWithin_iff] at h3
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.mp h3
  refine ⟨ε, hε, fun t ht => ?_⟩
  rw [← Real.ball_eq_Ioo] at ht
  obtain ⟨a, b⟩ := hb t ht.1 ht.2
  exact (mem_domPlus_iff_eig hBh hAh).mpr ⟨(mem_admD_iff_eig hBh hAh).mpr b, a⟩

/-- At an eigenvalue γ of B with positive multiplicity, x(h) tends to γ from either side. -/
theorem tendsto_xReal_atom (hB : Bᵀ = B) (hA : Aᵀ = A) (h : 0 < kerDim B γ) :
    Tendsto (xReal B A) (𝓝[≠] γ) (𝓝 γ) := by
  have hBh : (cx B).IsHermitian := real_symmetric_matrix_hermitian B hB
  have hAh : (cx A).IsHermitian := real_symmetric_matrix_hermitian A hA
  have hn : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hk0 : 0 < (Finset.univ.filter fun j => hBh.eigenvalues j = γ).card := by
    rw [lss_card_eig hB hBh γ]; exact h
  refine (tendsto_xEig_atom hn hk0 hAh.eigenvalues).congr' ?_
  filter_upwards [eventually_adm_atom hn hk0 hAh.eigenvalues] with t ht
  exact (xReal_eq_xEig hBh hAh ((mem_admD_iff_eig hBh hAh).mpr ht)).symm

/-- Every atom of the deterministic law is isolated in its support. -/
theorem atom_isolated [Nonempty p] (hB : Bᵀ = B) (hA : Aᵀ = A)
    (h : 0 < (detLaw B A).real {γ}) :
    ∃ δ > 0, Ioo (γ - δ) (γ + δ) ∩ (detLaw B A).support = {γ} := by
  have hrk := (atom_pos_iff hB hA).mp h
  obtain ⟨ε, hε, hD⟩ := mem_domPlus_near_atom hB hA hrk
  set X : ℝ → ℝ := Function.update (xReal B A) γ γ with hX
  have hXγ : X γ = γ := by simp [hX]
  have hXe : ∀ t, t ≠ γ → X t = xReal B A t := fun t ht => by simp [hX, ht]
  have hXn : ∀ t, t ≠ γ → X =ᶠ[𝓝 t] xReal B A := fun t ht => by
    filter_upwards [isOpen_ne.mem_nhds ht] with s hs using hXe s hs
  have hmem : ∀ t, t ≠ γ → |t - γ| < ε → t ∈ DomPlus B A := fun t ht h1 => by
    rw [abs_lt] at h1
    exact hD ⟨⟨by linarith, by linarith⟩, ht⟩
  have hcont : ∀ t, |t - γ| < ε → ContinuousAt X t := fun t h1 => by
    by_cases ht : t = γ
    · rw [ht, hX, continuousAt_update_same]
      exact tendsto_xReal_atom hB hA ((Nat.zero_le _).trans_lt hrk)
    · exact (differentiableAt_of_deriv_ne_zero (hmem t ht h1).2.ne').continuousAt.congr
        (hXn t ht).symm
  have hder : ∀ t, t ≠ γ → |t - γ| < ε → 0 < deriv X t := fun t ht h1 => by
    rw [(hXn t ht).deriv_eq]; exact (hmem t ht h1).2
  have c1 : ContinuousOn X (Icc γ (γ + ε / 2)) := fun t ht =>
    (hcont t (by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2])).continuousWithinAt
  have c2 : ContinuousOn X (Icc (γ - ε / 2) γ) := fun t ht =>
    (hcont t (by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2])).continuousWithinAt
  have m1 : StrictMonoOn X (Icc γ (γ + ε / 2)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) c1 fun t ht => by
      rw [interior_Icc] at ht
      exact hder t ht.1.ne' (by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2])
  have m2 : StrictMonoOn X (Icc (γ - ε / 2) γ) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) c2 fun t ht => by
      rw [interior_Icc] at ht
      exact hder t ht.2.ne (by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2])
  have p1 : γ < X (γ + ε / 2) := by
    have := m1 (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
      (by linarith : γ < γ + ε / 2)
    rwa [hXγ] at this
  have p2 : X (γ - ε / 2) < γ := by
    have := m2 (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
      (by linarith : γ - ε / 2 < γ)
    rwa [hXγ] at this
  have hoff : ∀ t, |t - γ| < ε → X t ≠ γ → X t ∉ (detLaw B A).support := fun t h1 h2 => by
    have ht : t ≠ γ := fun h0 => h2 (by rw [h0, hXγ])
    rw [hXe t ht]
    exact xReal_notMem_support hB hA (hmem t ht h1)
  refine ⟨min (X (γ + ε / 2) - γ) (γ - X (γ - ε / 2)), lt_min (by linarith) (by linarith), ?_⟩
  ext E
  rw [mem_inter_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    by_contra hne
    have h4 := min_le_left (X (γ + ε / 2) - γ) (γ - X (γ - ε / 2))
    have h5 := min_le_right (X (γ + ε / 2) - γ) (γ - X (γ - ε / 2))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc (by linarith) c2
        (show E ∈ Icc (X (γ - ε / 2)) (X γ) by rw [hXγ]; exact ⟨by linarith, hlt.le⟩)
      exact hoff t (by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]) hne h3
    · obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc (by linarith) c1
        (show E ∈ Icc (X γ) (X (γ + ε / 2)) by rw [hXγ]; exact ⟨hgt.le, by linarith⟩)
      exact hoff t (by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]) hne h3
  · rintro rfl
    have hδ : 0 < min (X (E + ε / 2) - E) (E - X (E - ε / 2)) :=
      lt_min (by linarith) (by linarith)
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rw [Measure.mem_support_iff_forall]
    intro U hU
    have h1 : 0 < detLaw B A {E} := by
      rw [measureReal_def, ENNReal.toReal_pos_iff] at h; exact h.1
    exact h1.trans_le (measure_mono (singleton_subset_iff.mpr (mem_of_mem_nhds hU)))

end Matrix

end AnisotropicLocalLaws
