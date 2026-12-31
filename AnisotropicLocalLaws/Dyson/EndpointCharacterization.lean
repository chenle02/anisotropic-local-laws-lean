import AnisotropicLocalLaws.Dyson.DensityOnComponents

/-! # Characterization of deterministic support endpoints

Each interval endpoint of the deterministic support is an eigenvalue of B or the image
of an admissible critical point of the real Dyson map.
-/

open MeasureTheory Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator BigOperators

noncomputable section

namespace AnisotropicLocalLaws

open EdgeBranch (pC)
open EdgeCoefficients (cQA)
open TraceFunctional (pbTrace)

variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  [Nonempty p] [Nonempty n] {B : Matrix p p ℝ} {A : Matrix n n ℝ}

/-- Off the support, the complex boundary parameter equals the real gap parameter. -/
private theorem hBdry_eq_hReal_off_support (hB : Bᵀ = B) (hA : Aᵀ = A) {E : ℝ}
    (hE : E ∉ (detLaw B A).support) :
    hBdry B A E = (hReal p A (detLaw B A) E : ℂ) := by
  obtain ⟨hg, -, hm⟩ := gap_forward hB hA hE
  have hU := (mem_admD_iff.mp hg.1).2
  rw [extMtC_ofReal, hm] at hU
  have ht := tendsto_mdet_of_tendsto hB hA hE
    ((tendsto_vertical E).mono_right nhdsWithin_le_nhds)
    (show ∀ᶠ η : ℝ in 𝓝[>] 0,
      0 < ((E : ℂ) + (η : ℂ) * Complex.I).im by
      filter_upwards [self_mem_nhdsWithin] with η hη
      simpa using hη)
  have hφ := (phi_hasDerivAt A hU).continuousAt.tendsto.comp ht
  have hz := ((tendsto_vertical E).mono_right nhdsWithin_le_nhds).sub hφ
  have he : (E : ℂ) - phi A (mReal p n (detLaw B A) E : ℂ) =
      (hReal p A (detLaw B A) E : ℂ) := by
    rw [hReal, phi_ofReal, Complex.ofReal_sub]
  rw [he] at hz
  exact (show Tendsto (fun η : ℝ =>
    hdet B A ((E : ℂ) + (η : ℂ) * Complex.I)) (𝓝[>] 0)
      (𝓝 (hReal p A (detLaw B A) E : ℂ)) from hz).limUnder_eq

/-- A support point approached from its complement is spectral or a critical image. -/
private theorem support_frontier_critical (hB : Bᵀ = B) (hA : Aᵀ = A) {E : ℝ}
    (hE : E ∈ (detLaw B A).support) (hc : E ∈ closure (detLaw B A).supportᶜ) :
    E ∈ spectrum ℝ B ∨
      ∃ h ∈ admD B A, deriv (xReal B A) h = 0 ∧ xReal B A h = E := by
  classical
  by_cases hs : E ∈ spectrum ℝ B
  · exact Or.inl hs
  right
  have hb := mem_bddSet hB hA (Or.inl hs)
  have hBh : (cx B).IsHermitian := real_symmetric_matrix_hermitian B hB
  have hAh : (cx A).IsHermitian := real_symmetric_matrix_hermitian A hA
  let F := 𝓝[(detLaw B A).supportᶜ] E
  have : F.NeBot := mem_closure_iff_nhdsWithin_neBot.mp hc
  have ht : Tendsto (hBdry B A) F (𝓝 (hBdry B A E)) :=
    ((continuousOn_hBdry hB hA E hb).continuousAt
      (isOpen_bddSet.mem_nhds hb)).tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t in F,
      hBdry B A t = (hReal p A (detLaw B A) t : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hBdry_eq_hReal_off_support hB hA ht
  have him : (hBdry B A E).im = 0 := by
    apply tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp ht)
    exact tendsto_const_nhds.congr' (hev.mono fun t ht => by simp [ht])
  let h := (hBdry B A E).re
  have hh : (h : ℂ) = hBdry B A E := by
    apply Complex.ext
    · rfl
    · simp [him]
  have hr : Tendsto (hReal p A (detLaw B A)) F (𝓝 h) :=
    ((Complex.continuous_re.tendsto _).comp ht).congr'
      (hev.mono fun t ht => by simp [ht])
  obtain ⟨-, hv, hd, hz, -, -, -⟩ := bdry_spec hB hA hBh hAh hb
  rw [← hh] at hv hd hz
  have hp : pC (Fintype.card n : ℝ) hBh.eigenvalues (h : ℂ) =
      (pbTrace (Fintype.card n : ℝ) hBh.eigenvalues h : ℂ) := by
    simp only [pC, pbTrace]
    push_cast
    rfl
  have hv' : ∀ j, hBh.eigenvalues j ≠ h := by
    intro j hj
    exact hv j (by rw [hj]; simp)
  have hd' : ∀ i, 1 + hAh.eigenvalues i *
      pbTrace (Fintype.card n : ℝ) hBh.eigenvalues h ≠ 0 := by
    intro i hi
    apply hd i
    rw [hp]
    exact_mod_cast hi
  have ha : h ∈ admD B A := (mem_admD_iff_eig hBh hAh).mpr ⟨hv', hd'⟩
  have hx : xReal B A h = E := by
    rw [xReal_eq_xEig hBh hAh ha]
    have he : zS (Fintype.card n : ℝ) hBh.eigenvalues hAh.eigenvalues (h : ℂ) =
        (xEig (Fintype.card n : ℝ) hBh.eigenvalues hAh.eigenvalues h : ℂ) := by
      simp only [zS, hp, cQA, xEig, div_eq_mul_inv]
      push_cast
      rfl
    rw [he] at hz
    exact_mod_cast hz
  have hnonneg : 0 ≤ xEigD (Fintype.card n : ℝ) hBh.eigenvalues hAh.eigenvalues h := by
    apply ge_of_tendsto ((continuousAt_xEigD hv' hd').tendsto.comp hr)
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact ((mem_domPlus_iff_eig hBh hAh).mp (gap_forward hB hA ht).1).2.le
  have hder : deriv (xReal B A) h = 0 := by
    rw [(xReal_hasDerivAt_eig hBh hAh ha).deriv]
    apply le_antisymm _ hnonneg
    by_contra hpos
    have hg : h ∈ DomPlus B A :=
      (mem_domPlus_iff_eig hBh hAh).mpr ⟨ha, lt_of_not_ge hpos⟩
    exact xReal_notMem_support hB hA hg (hx.symm ▸ hE)
  exact ⟨h, ha, hder, hx⟩

/-- Both ends of an interval connected component are approached by the complement. -/
private theorem component_end_closure {S : Set ℝ} {l u : ℝ}
    (hl : connectedComponentIn S l = Icc l u)
    (hu : connectedComponentIn S u = Icc l u) :
    l ∈ closure Sᶜ ∧ u ∈ closure Sᶜ := by
  constructor
  · rw [closure_compl, mem_compl_iff]
    intro hint
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
    have hseg : Icc (l - ε / 2) l ⊆ S := by
      intro t ht
      apply hsub
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith [ht.2] : t - l ≤ 0)]
      linarith [ht.1, ht.2]
    have ht : l - ε / 2 ∈ connectedComponentIn S l :=
      (isPreconnected_Icc.subset_connectedComponentIn
        (right_mem_Icc.mpr (by linarith)) hseg) (left_mem_Icc.mpr (by linarith))
    rw [hl] at ht
    linarith [ht.1]
  · rw [closure_compl, mem_compl_iff]
    intro hint
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
    have hseg : Icc u (u + ε / 2) ⊆ S := by
      intro t ht
      apply hsub
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [ht.1] : 0 ≤ t - u)]
      linarith [ht.1, ht.2]
    have ht : u + ε / 2 ∈ connectedComponentIn S u :=
      (isPreconnected_Icc.subset_connectedComponentIn
        (left_mem_Icc.mpr (by linarith)) hseg) (right_mem_Icc.mpr (by linarith))
    rw [hu] at ht
    linarith [ht.2]

/-- Each interval endpoint is an eigenvalue of B or the image of an admissible point
where the derivative of the real Dyson map vanishes. -/
theorem IsSuppDecomp.endpoint (hB : Bᵀ = B) (hA : Aᵀ = A) {N : ℕ} {l u : Fin N → ℝ}
    (H : IsSuppDecomp B A l u) (k : Fin N) :
    (l k ∈ spectrum ℝ B ∨
      ∃ h ∈ admD B A, deriv (xReal B A) h = 0 ∧ xReal B A h = l k) ∧
    (u k ∈ spectrum ℝ B ∨
      ∃ h ∈ admD B A, deriv (xReal B A) h = 0 ∧ xReal B A h = u k) := by
  have hl : l k ∈ Icc (l k) (u k) := ⟨le_rfl, (H.1 k).le⟩
  have hu : u k ∈ Icc (l k) (u k) := ⟨(H.1 k).le, le_rfl⟩
  obtain ⟨hcl, hcu⟩ := component_end_closure (H.component k hl) (H.component k hu)
  have hsub : Icc (l k) (u k) ⊆ (detLaw B A).support := by
    intro t ht
    rw [H.2.2]
    exact Or.inr (mem_iUnion.mpr ⟨k, ht⟩)
  exact ⟨support_frontier_critical hB hA (hsub hl) hcl,
    support_frontier_critical hB hA (hsub hu) hcu⟩

/-- The support decomposes into isolated spectral atoms and ordered nondegenerate
intervals with density rhoDet, whose endpoints are spectral values or critical images. -/
theorem decomposition_support_endpoints (hB : Bᵀ = B) (hA : Aᵀ = A) :
    ∃ (N : ℕ) (l u : Fin N → ℝ), IsSuppDecomp B A l u ∧
      (∀ k, ∀ g ∈ detAtoms B A, g < l k ∨ u k < g) ∧
      (∀ g ∈ detAtoms B A, g ∈ spectrum ℝ B ∧
        ∃ δ > 0, Ioo (g - δ) (g + δ) ∩ (detLaw B A).support = {g}) ∧
      (∀ k, (detLaw B A).restrict (Icc (l k) (u k)) =
        (volume.restrict (Icc (l k) (u k))).withDensity
          fun E => ENNReal.ofReal (rhoDet B A E)) ∧
      ∀ k,
        (l k ∈ spectrum ℝ B ∨
          ∃ h ∈ admD B A, deriv (xReal B A) h = 0 ∧ xReal B A h = l k) ∧
        (u k ∈ spectrum ℝ B ∨
          ∃ h ∈ admD B A, deriv (xReal B A) h = 0 ∧ xReal B A h = u k) := by
  obtain ⟨N, l, u, H, ha, hi, hd⟩ := decomposition_support_density hB hA
  exact ⟨N, l, u, H, ha, hi, hd, fun k => H.endpoint hB hA k⟩

end AnisotropicLocalLaws
