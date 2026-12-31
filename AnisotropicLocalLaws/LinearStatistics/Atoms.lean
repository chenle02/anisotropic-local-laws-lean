import AnisotropicLocalLaws.Eigenvalues.AtomInput

/-! # Atom masses and empirical eigenvalue multiplicities

`lss_atom_mass` relates the mass of a deterministic atom to its multiplicity in B
and the rank of A. `lss_card_eig` identifies multiplicity with kernel dimension.
`lss_kerDim_ge` bounds the kernel dimension after adding ZᵀAZ.
`lss_atom_le` shows that every deterministic singleton mass is at most its empirical mass.
-/

open MeasureTheory Filter Set Topology
open scoped Matrix BigOperators ENNReal
open AnisotropicLocalLaws.StieltjesTransform (stieltjes)

namespace AnisotropicLocalLaws

/-- `η S_F(γ + iη) → i F({γ})` as `η ↓ 0`. -/
theorem lss_tendsto_mul_stieltjes (F : Measure ℝ) [IsFiniteMeasure F] (γ : ℝ) :
    Tendsto (fun η : ℝ => (η : ℂ) * stieltjes F ⟨γ, η⟩) (𝓝[>] 0)
      (𝓝 ((F.real {γ} : ℂ) * Complex.I)) := by
  have e1 : ∀ η : ℝ, (η : ℂ) * stieltjes F ⟨γ, η⟩ = ∫ t : ℝ, (η : ℂ) * ((t : ℂ) - ⟨γ, η⟩)⁻¹ ∂F :=
    fun η => by rw [stieltjes, integral_const_mul]
  have e2 : (F.real {γ} : ℂ) * Complex.I =
      ∫ t : ℝ, ({γ} : Set ℝ).indicator (fun _ => Complex.I) t ∂F := by
    rw [integral_indicator_const _ (measurableSet_singleton γ), Complex.real_smul]
  simp only [e1]
  rw [e2]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun η => ?_) ?_ (integrable_const 1) (Eventually.of_forall fun t => ?_)
  · exact (measurable_const.mul
      ((Complex.measurable_ofReal.sub measurable_const).inv)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with η hη
    refine Eventually.of_forall fun t => ?_
    have hη0 : (0 : ℝ) < η := hη
    have h1 : η ≤ ‖(t : ℂ) - ⟨γ, η⟩‖ := by
      have := Complex.abs_im_le_norm ((t : ℂ) - ⟨γ, η⟩)
      simpa [abs_of_pos hη0] using this
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hη0.le, ← div_eq_mul_inv]
    exact div_le_one_of_le₀ h1 (norm_nonneg _)
  · by_cases ht : t = γ
    · subst ht
      rw [indicator_of_mem (mem_singleton t)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with η hη
      have hη0 : (η : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hη)
      have : (t : ℂ) - ⟨t, η⟩ = -(η * Complex.I) := by
        apply Complex.ext <;> simp
      rw [this, inv_neg, mul_inv, Complex.inv_I]
      field_simp
    · rw [indicator_of_notMem (by simpa using ht)]
      have hc : Continuous fun η : ℝ => (⟨γ, η⟩ : ℂ) := by
        have : (fun η : ℝ => (⟨γ, η⟩ : ℂ)) = fun η : ℝ => (γ : ℂ) + η * Complex.I := by
          funext η; apply Complex.ext <;> simp
        rw [this]; fun_prop
      have h0 : (t : ℂ) - ⟨γ, 0⟩ ≠ 0 := by
        intro h
        have := congrArg Complex.re h
        simp at this
        exact ht (by linarith)
      have h1 : Tendsto (fun η : ℝ => (η : ℂ) * ((t : ℂ) - ⟨γ, η⟩)⁻¹) (𝓝 0)
          (𝓝 ((0 : ℝ) * ((t : ℂ) - ⟨γ, 0⟩)⁻¹)) :=
        (Complex.continuous_ofReal.tendsto 0).mul
          (((tendsto_const_nhds (x := (t : ℂ))).sub (hc.tendsto 0)).inv₀ h0)
      rw [Complex.ofReal_zero, zero_mul] at h1
      exact h1.mono_left nhdsWithin_le_nhds

section Matrix
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ}

/-- `p F({γ}) + rank A = k_B(γ)` where `F({γ}) > 0`, in terms of eigenvalue counts. -/
theorem lss_atom_count [Nonempty p] [Nonempty n] (hB : Bᵀ = B) (hA : Aᵀ = A)
    (hBh : (cx B).IsHermitian) (hAh : (cx A).IsHermitian) {γ : ℝ}
    (hγ : 0 < (detLaw B A).real {γ}) :
    (Fintype.card p : ℝ) * (detLaw B A).real {γ} +
        (Finset.univ.filter fun j => hAh.eigenvalues j ≠ 0).card =
      (Finset.univ.filter fun i => hBh.eigenvalues i = γ).card := by
  have hp : (0 : ℝ) < Fintype.card p := by exact_mod_cast Fintype.card_pos
  have hn : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hnC : (Fintype.card n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  set w := (detLaw B A).real {γ} with hw
  set y : ℝ := (Fintype.card p : ℝ) / Fintype.card n with hy
  have hy0 : 0 < y := div_pos hp hn
  set r := (Finset.univ.filter fun j => hAh.eigenvalues j ≠ 0).card with hr
  set k := (Finset.univ.filter fun i => hBh.eigenvalues i = γ).card with hk
  set ℓ : ℂ := (y : ℂ) * ((w : ℂ) * Complex.I) with hℓ
  have hℓ0 : ℓ ≠ 0 := by
    have h1 : (y : ℂ) ≠ 0 := by exact_mod_cast hy0.ne'
    have h2 : (w : ℂ) ≠ 0 := by exact_mod_cast hγ.ne'
    exact mul_ne_zero h1 (mul_ne_zero h2 Complex.I_ne_zero)
  set m : ℝ → ℂ := fun η => mdet B A ⟨γ, η⟩ with hm
  set q : ℝ → ℂ := fun η => phi A (m η) with hq
  -- `η m → ℓ`
  have t1 : Tendsto (fun η : ℝ => (η : ℂ) * m η) (𝓝[>] 0) (𝓝 ℓ) := by
    refine ((lss_tendsto_mul_stieltjes (detLaw B A) γ).const_mul (y : ℂ)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η hη
    simp only [hm]
    rw [mdet_rep hB hA ⟨γ, η⟩ hη]; ring
  have tη : Tendsto (fun η : ℝ => (η : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using this
  -- `q/η → r/(nℓ)`
  have t2 : Tendsto (fun η : ℝ => q η / η) (𝓝[>] 0)
      (𝓝 ((Fintype.card n : ℂ)⁻¹ * (r * ℓ⁻¹))) := by
    have e : (r : ℂ) * ℓ⁻¹ = ∑ j, if hAh.eigenvalues j ≠ 0 then ℓ⁻¹ else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [e]
    have h1 : Tendsto (fun η : ℝ => (Fintype.card n : ℂ)⁻¹ * ∑ j, (hAh.eigenvalues j : ℂ) /
        ((η : ℂ) + hAh.eigenvalues j * (η * m η))) (𝓝[>] 0)
        (𝓝 ((Fintype.card n : ℂ)⁻¹ * ∑ j, if hAh.eigenvalues j ≠ 0 then ℓ⁻¹ else 0)) := by
      refine (tendsto_finsetSum _ fun j _ => ?_).const_mul _
      by_cases ha : hAh.eigenvalues j = 0
      · simp [ha]
      · have haC : (hAh.eigenvalues j : ℂ) ≠ 0 := by exact_mod_cast ha
        rw [ite_eq_left ha]
        have h2 := (tendsto_const_nhds (x := (hAh.eigenvalues j : ℂ))).div
          (tη.add (t1.const_mul (hAh.eigenvalues j : ℂ)))
          (by rw [zero_add]; exact mul_ne_zero haC hℓ0)
        refine h2.trans (le_of_eq ?_)
        congr 1
        field_simp
        ring
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η hη
    have hη0 : (η : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hη)
    have him := (mdet_spec hB hA (z := ⟨γ, η⟩) hη).1
    simp only [hq, hm]
    rw [phi_eq_cQA hAh him, EdgeCoefficients.cQA, mul_div_assoc, Finset.sum_div]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have h3 : 1 + (hAh.eigenvalues j : ℂ) * mdet B A ⟨γ, η⟩ ≠ 0 := one_add_real_mul_ne him _
    rw [div_div]
    congr 1
    ring
  -- `(h - γ)/η → ρ`, `h = z - q`
  set ρ : ℂ := Complex.I - (Fintype.card n : ℂ)⁻¹ * (r * ℓ⁻¹) with hρ
  have hρ1 : ℓ * ρ = -((y * w : ℝ) : ℂ) - (Fintype.card n : ℂ)⁻¹ * r := by
    rw [hρ, mul_sub]
    have h1 : ℓ * Complex.I = -((y * w : ℝ) : ℂ) := by
      rw [hℓ, mul_assoc, mul_assoc, Complex.I_mul_I]; push_cast; ring
    rw [h1]
    congr 1
    field_simp
  have hρ0 : ρ ≠ 0 := by
    intro h
    rw [h, mul_zero] at hρ1
    have h2' : ((-(y * w) - (Fintype.card n : ℝ)⁻¹ * r : ℝ) : ℂ) = 0 := by
      rw [Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_mul (_⁻¹), Complex.ofReal_inv,
        Complex.ofReal_natCast, Complex.ofReal_natCast]
      exact hρ1.symm
    have h2 : -(y * w) - (Fintype.card n : ℝ)⁻¹ * r = 0 := by exact_mod_cast h2'
    have h3 : 0 < y * w := mul_pos hy0 hγ
    have h4 : 0 ≤ (Fintype.card n : ℝ)⁻¹ * r := by positivity
    linarith
  have t3 : Tendsto (fun η : ℝ => Complex.I - q η / η) (𝓝[>] 0) (𝓝 ρ) :=
    tendsto_const_nhds.sub t2
  -- the Dyson equation
  have t4 : Tendsto (fun η : ℝ => (η : ℂ) * m η) (𝓝[>] 0)
      (𝓝 ((Fintype.card n : ℂ)⁻¹ * ((k : ℂ) * -ρ⁻¹))) := by
    have e : (k : ℂ) * -ρ⁻¹ = ∑ i, if hBh.eigenvalues i = γ then -ρ⁻¹ else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [e]
    have h1 : Tendsto (fun η : ℝ => (Fintype.card n : ℂ)⁻¹ * ∑ i, (η : ℂ) /
        (((hBh.eigenvalues i - γ : ℝ) : ℂ) - η * (Complex.I - q η / η))) (𝓝[>] 0)
        (𝓝 ((Fintype.card n : ℂ)⁻¹ * ∑ i, if hBh.eigenvalues i = γ then -ρ⁻¹ else 0)) := by
      refine (tendsto_finsetSum _ fun i _ => ?_).const_mul _
      by_cases hb : hBh.eigenvalues i = γ
      · rw [ite_eq_left hb]
        refine ((t3.inv₀ hρ0).neg).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with η hη
        have hη0 : (η : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hη)
        rw [hb, sub_self, Complex.ofReal_zero, zero_sub, div_neg, div_mul_cancel_left₀ hη0]
      · rw [ite_eq_right hb]
        have h0 : ((hBh.eigenvalues i - γ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hb
        have h2 := tη.div ((tendsto_const_nhds (x := ((hBh.eigenvalues i - γ : ℝ) : ℂ))).sub
          (tη.mul t3)) (by rwa [zero_mul, sub_zero])
        rwa [zero_div] at h2
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η hη
    have hη0 : (η : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hη)
    have hs := mdet_spec hB hA (z := ⟨γ, η⟩) hη
    have hs2 := hs.2
    rw [trace_Mof_eq_pC (n := n) hBh (im_sub_phi_pos hA (z := ⟨γ, η⟩) hη hs.1),
      EdgeBranch.pC] at hs2
    simp only [hm]
    conv_rhs => rw [hs2]
    push_cast
    rw [mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_eq_mul_inv]
    congr 2
    have hz : (⟨γ, η⟩ : ℂ) = γ + η * Complex.I := by apply Complex.ext <;> simp
    rw [mul_sub, mul_div_cancel₀ _ hη0]
    simp only [hq, hm]
    linear_combination hz
  have h5 := tendsto_nhds_unique t1 t4
  have h6 : ℓ * ρ = -((Fintype.card n : ℂ)⁻¹ * k) := by
    rw [h5]; field_simp
  rw [hρ1] at h6
  have h7 : (y * w + (Fintype.card n : ℝ)⁻¹ * r : ℝ) = (Fintype.card n : ℝ)⁻¹ * k := by
    have : ((y * w + (Fintype.card n : ℝ)⁻¹ * r : ℝ) : ℂ) =
        (((Fintype.card n : ℝ)⁻¹ * k : ℝ) : ℂ) := by
      push_cast at h6 ⊢
      linear_combination -h6
    exact_mod_cast this
  rw [hy] at h7
  field_simp at h7
  linarith

/-- The multiplicity of an eigenvalue of a Hermitian matrix and the rank of `M - γ`. -/
theorem lss_card_add_rank {M : Matrix p p ℂ} (hM : M.IsHermitian) (γ : ℝ) :
    (Finset.univ.filter fun i => hM.eigenvalues i = γ).card +
      (M - (γ : ℂ) • (1 : Matrix p p ℂ)).rank = Fintype.card p := by
  set U : Matrix p p ℂ := (hM.eigenvectorUnitary : Matrix p p ℂ) with hU
  have u1 : U * star U = 1 := Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have e1 : M - (γ : ℂ) • (1 : Matrix p p ℂ) =
      U * Matrix.diagonal (fun i => ((hM.eigenvalues i - γ : ℝ) : ℂ)) * star U := by
    have h1 : M = U * Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues) * star U := by
      have := hM.spectral_theorem
      rwa [Unitary.conjStarAlgAut_apply] at this
    have h2 : Matrix.diagonal (fun i => ((hM.eigenvalues i - γ : ℝ) : ℂ)) =
        Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues) - (γ : ℂ) • (1 : Matrix p p ℂ) := by
      ext i j
      by_cases hij : i = j <;> simp [hij, Matrix.diagonal]
    rw [h2, mul_sub, sub_mul, ← h1, Matrix.mul_smul, Matrix.smul_mul, mul_one, u1]
  have d1 : IsUnit U.det := by
    refine IsUnit.of_mul_eq_one (star U).det ?_
    rw [← Matrix.det_mul, u1, Matrix.det_one]
  have d2 : IsUnit (star U).det := by
    refine IsUnit.of_mul_eq_one U.det ?_
    rw [mul_comm, ← Matrix.det_mul, u1, Matrix.det_one]
  rw [e1, Matrix.rank_mul_eq_left_of_isUnit_det _ _ d2,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ d1, Matrix.rank_diagonal, Fintype.card_subtype]
  have e2 : (Finset.univ.filter fun i => ((hM.eigenvalues i - γ : ℝ) : ℂ) ≠ 0) =
      Finset.univ.filter fun i => ¬ hM.eigenvalues i = γ :=
    Finset.filter_congr fun i _ => by rw [Ne, Complex.ofReal_eq_zero, sub_eq_zero]
  rw [e2, Finset.card_filter_add_card_filter_not, Finset.card_univ]

theorem lss_kerDim_add_rank (B : Matrix p p ℝ) (γ : ℝ) :
    kerDim B γ + (B - γ • (1 : Matrix p p ℝ)).rank = Fintype.card p := by
  have h := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (B - γ • (1 : Matrix p p ℝ)))
  rw [Module.finrank_fintype_fun_eq_card, add_comm] at h
  exact h

/-- **`k_B(γ)` is the multiplicity of the eigenvalue `γ`.** -/
theorem lss_card_eig (hB : Bᵀ = B) (hBh : (cx B).IsHermitian) (γ : ℝ) :
    (Finset.univ.filter fun i => hBh.eigenvalues i = γ).card = kerDim B γ := by
  have h1 := lss_card_add_rank hBh γ
  have h2 := lss_kerDim_add_rank B γ
  rw [← cx_sub_real_smul, rank_cx_of_symm (by simp [hB])] at h1
  omega

/-- At a deterministic atom γ, `p F({γ}) + rank A = kerDim B γ`. -/
theorem lss_atom_mass [Nonempty p] [Nonempty n] (hB : Bᵀ = B) (hA : Aᵀ = A) {γ : ℝ}
    (hγ : 0 < (detLaw B A).real {γ}) :
    (Fintype.card p : ℝ) * (detLaw B A).real {γ} + A.rank = kerDim B γ := by
  have hBh : (cx B).IsHermitian := real_symmetric_matrix_hermitian B hB
  have hAh : (cx A).IsHermitian := real_symmetric_matrix_hermitian A hA
  have h := lss_atom_count hB hA hBh hAh hγ
  rwa [lss_card_eig hB hBh, ← Fintype.card_subtype, ← hAh.rank_eq_card_non_zero_eigs,
    rank_cx_of_symm hA] at h

omit [DecidableEq n] in
/-- For every Z and γ, `kerDim B γ ≤ kerDim (B + ZᵀAZ) γ + rank A`. -/
theorem lss_kerDim_ge (B : Matrix p p ℝ) (A : Matrix n n ℝ) (Z : Matrix n p ℝ) (γ : ℝ) :
    kerDim B γ ≤ kerDim (B + Zᵀ * A * Z) γ + A.rank := by
  set K₁ := LinearMap.ker (Matrix.toLin' (B - γ • (1 : Matrix p p ℝ))) with hK₁
  set K₂ := LinearMap.ker (Matrix.toLin' (Zᵀ * A * Z)) with hK₂
  have h1 : K₁ ⊓ K₂ ≤ LinearMap.ker (Matrix.toLin' (B + Zᵀ * A * Z - γ • (1 : Matrix p p ℝ))) := by
    intro v hv
    have a1 : Matrix.toLin' (B - γ • (1 : Matrix p p ℝ)) v = 0 := hv.1
    have a2 : Matrix.toLin' (Zᵀ * A * Z) v = 0 := hv.2
    rw [LinearMap.mem_ker, add_sub_right_comm, map_add, LinearMap.add_apply, a1, a2, add_zero]
  have h2 := Submodule.finrank_mono h1
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq K₁ K₂
  have h4 : Module.finrank ℝ ↥(K₁ ⊔ K₂) ≤ Fintype.card p := by
    have := Submodule.finrank_le (K₁ ⊔ K₂)
    rwa [Module.finrank_fintype_fun_eq_card] at this
  have h5 : (Zᵀ * A * Z).rank + Module.finrank ℝ K₂ = Fintype.card p := by
    have := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (Zᵀ * A * Z))
    rwa [Module.finrank_fintype_fun_eq_card] at this
  have h6 : (Zᵀ * A * Z).rank ≤ A.rank :=
    (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  change Module.finrank ℝ K₁ ≤ Module.finrank ℝ _ + _
  omega

theorem lss_empirical_singleton {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℝ) (γ : ℝ) :
    EmpiricalMeasure.empiricalMeasure v {γ} =
      (Fintype.card ι : ℝ≥0∞)⁻¹ * (Finset.univ.filter fun i => v i = γ).card := by
  rw [EmpiricalMeasure.empiricalMeasure, Measure.smul_apply, Measure.finsetSum_apply,
    smul_eq_mul]
  congr 1
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Measure.dirac_apply' _ (measurableSet_singleton γ)]
  by_cases h : v i = γ <;> simp [h]

/-- The empirical singleton mass is at least the deterministic singleton mass for every Z. -/
theorem lss_atom_le [Nonempty p] [Nonempty n] (hB : Bᵀ = B) (hA : Aᵀ = A) (Z : Matrix n p ℝ)
    (hH : (cx (B + Zᵀ * A * Z)).IsHermitian) (γ : ℝ) :
    detLaw B A {γ} ≤ EmpiricalMeasure.empiricalMeasure hH.eigenvalues {γ} := by
  have hHs : (B + Zᵀ * A * Z)ᵀ = B + Zᵀ * A * Z := by
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hA, hB, Matrix.mul_assoc]
  rcases (measureReal_nonneg (μ := detLaw B A) (s := {γ})).eq_or_lt with h0 | h0
  · rw [(measureReal_eq_zero_iff (by finiteness)).mp h0.symm]; exact zero_le
  · have h1 := lss_atom_mass hB hA h0
    have h2 : (kerDim B γ : ℝ) ≤ kerDim (B + Zᵀ * A * Z) γ + A.rank := by
      exact_mod_cast lss_kerDim_ge B A Z γ
    have hp : (0 : ℝ) < Fintype.card p := by exact_mod_cast Fintype.card_pos
    rw [lss_empirical_singleton, lss_card_eig hHs hH, ← ofReal_measureReal (by finiteness),
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hp,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [inv_mul_eq_div, le_div_iff₀ hp]
    linarith

end Matrix

end AnisotropicLocalLaws
