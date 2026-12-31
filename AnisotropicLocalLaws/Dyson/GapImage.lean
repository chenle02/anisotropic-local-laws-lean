import AnisotropicLocalLaws.Component.ExteriorPoint
import AnisotropicLocalLaws.Dyson.RealBranchEigenvalues

/-! # Parametrizing the complement of the deterministic support

`gap_forward` maps a real point outside the support to an admissible parameter
with positive derivative. `domPlus_param` identifies the inverse parameters.
`gap_image_bijOn` proves that the real Dyson map is a bijection onto the support complement.
`gapD_first` excludes the spectrum of B from the transformed parameter.
-/

open MeasureTheory Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator BigOperators
open AnisotropicLocalLaws.StieltjesTransform (stieltjes)

namespace AnisotropicLocalLaws

variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ}

/-- For a fixed pair A and B, some positive τ₀ bounds their norms and the aspect ratio
by τ₀⁻¹. -/
theorem exists_tau0 (B : Matrix p p ℝ) (A : Matrix n n ℝ) : ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ ≤ 1 ∧
    ‖cx A‖ ≤ τ₀⁻¹ ∧ ‖cx B‖ ≤ τ₀⁻¹ ∧ (Fintype.card p : ℝ) / Fintype.card n ≤ τ₀⁻¹ := by
  have hy : 0 ≤ (Fintype.card p : ℝ) / Fintype.card n := by positivity
  have h1 := norm_nonneg (cx A)
  have h2 := norm_nonneg (cx B)
  set T := 1 + ‖cx A‖ + ‖cx B‖ + (Fintype.card p : ℝ) / Fintype.card n with hT
  have hT1 : 1 ≤ T := by linarith
  refine ⟨T⁻¹, inv_pos.mpr (by linarith), inv_le_one_of_one_le₀ hT1, ?_, ?_, ?_⟩ <;>
    rw [inv_inv] <;> linarith

variable [Nonempty p] [Nonempty n]

theorem supp_isLimitLaw (hB : Bᵀ = B) (hA : Aᵀ = A) : IsLimitLaw B A (detLaw B A) :=
  ⟨inferInstance, fun _ hz => mdet_eq_detLaw hB hA hz⟩

/-- Outside the support, `h(E)` lies in the positive-derivative domain,
`x(h(E)) = E`, and `m̃(h(E)) = m(E)`. -/
theorem gap_forward (hB : Bᵀ = B) (hA : Aᵀ = A) {E : ℝ} (hE : E ∉ (detLaw B A).support) :
    hReal p A (detLaw B A) E ∈ DomPlus B A ∧ xReal B A (hReal p A (detLaw B A) E) = E ∧
      mtilde n B (hReal p A (detLaw B A) E) = mReal p n (detLaw B A) E := by
  obtain ⟨d, hd, h⟩ := exists_dist_of_notMem_support hE
  obtain ⟨τ₀, h0, h01, h1, h2, h3⟩ := exists_tau0 B A
  obtain ⟨-, a, b, c, -⟩ := hReal_mem_DomPlus hB hA (supp_isLimitLaw hB hA) hd h
    (c := 8 * τ₀⁻¹ ^ 2 * (1 + (|E| + 1))) fun η hη hη1 => by
      refine (norm_h_le hB hA (by rw [zpt_im]; exact hη) h0 h01 h1 h2 h3).trans ?_
      have h4 := norm_zpt_le E η
      rw [abs_of_pos hη] at h4
      gcongr
      linarith
  exact ⟨a, b, c⟩

/-- `m` is continuous at a point off the support, from all of the upper half plane. -/
theorem tendsto_mdet_of_tendsto (hB : Bᵀ = B) (hA : Aᵀ = A) {E : ℝ}
    (hE : E ∉ (detLaw B A).support) {ι : Type*} {f : Filter ι} {w : ι → ℂ}
    (hw : Tendsto w f (𝓝 (E : ℂ))) (him : ∀ᶠ i in f, 0 < (w i).im) :
    Tendsto (fun i => mdet B A (w i)) f (𝓝 (mReal p n (detLaw B A) E : ℂ)) := by
  obtain ⟨d, hd, h⟩ := exists_dist_of_notMem_support hE
  have hc : ContinuousAt (stieltjes (detLaw B A)) (E : ℂ) :=
    ((stieltjes_differentiableOn_ball _ h).differentiableAt
      (Metric.ball_mem_nhds _ hd)).continuousAt
  have h1 := (hc.tendsto.comp hw).const_mul (((Fintype.card p : ℝ) / Fintype.card n : ℝ) : ℂ)
  rw [stieltjes_ofReal_eq_stj, ← Complex.ofReal_mul] at h1
  exact h1.congr' (him.mono fun i hi => (mdet_rep hB hA _ hi).symm)

/-- **The parameter of a point of `𝒟₊`**: `m̃(h) = m(x(h))` and `h = x(h) - φ(m(x(h)))`. -/
theorem domPlus_param (hB : Bᵀ = B) (hA : Aᵀ = A) {h : ℝ} (hh : h ∈ DomPlus B A) :
    mtilde n B h = mReal p n (detLaw B A) (xReal B A h) ∧
      hReal p A (detLaw B A) (xReal B A h) = h := by
  have hE := xReal_notMem_support hB hA hh
  obtain ⟨hadm, hder⟩ := hh
  obtain ⟨s, hs, -⟩ := extZC_hasDerivAt hB hA hadm
  rw [(xReal_hasDerivAt hs).deriv] at hder
  have hg : Tendsto (fun t : ℝ => zpt h t) (𝓝[>] 0) (𝓝 (h : ℂ)) := by
    have h1 : Continuous fun t : ℝ => zpt h t := by unfold zpt; fun_prop
    have h2 := h1.tendsto 0
    rw [show zpt h 0 = (h : ℂ) by simp [zpt]] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have him : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < (extZC B A (zpt h t)).im := by
    filter_upwards [hg.eventually ((hasDerivAt_iff_isLittleO.mp hs).def (half_pos hder)),
      self_mem_nhdsWithin] with t h1 ht
    have ht0 : 0 < t := ht
    rw [zpt_sub, abs_of_pos ht0, extZC_ofReal] at h1
    have h2 := (Complex.abs_im_le_norm _).trans h1
    have h3 : (extZC B A (zpt h t) - (xReal B A h : ℂ) - (zpt h t - (h : ℂ)) • (s : ℂ)).im =
        (extZC B A (zpt h t)).im - t * s := by
      simp [zpt, Complex.mul_im]
    rw [h3] at h2
    have h4 := (abs_le.mp h2).1
    have : 0 < t * s := mul_pos ht0 hder
    linarith
  have hz := hs.continuousAt.tendsto.comp hg
  rw [extZC_ofReal] at hz
  have l1 := tendsto_mdet_of_tendsto hB hA hE hz him
  have hm := (extMtC_hasDerivAt (n := n) B (mem_admD_iff.mp hadm).1).continuousAt.tendsto.comp hg
  rw [extMtC_ofReal] at hm
  have l2 : Tendsto (fun t : ℝ => mdet B A ((extZC B A ∘ fun t => zpt h t) t)) (𝓝[>] 0)
      (𝓝 (mtilde n B h : ℂ)) := by
    refine hm.congr' ?_
    filter_upwards [him, self_mem_nhdsWithin] with t h1 ht
    exact (edge_identify hB hA (h := zpt h t) (by rw [zpt_im]; exact ht) h1 rfl).1.symm
  have e : mtilde n B h = mReal p n (detLaw B A) (xReal B A h) := by
    exact_mod_cast tendsto_nhds_unique l2 l1
  refine ⟨e, ?_⟩
  rw [hReal, ← e, xReal]; ring

/-- The real Dyson map is a bijection from its positive-derivative admissible domain
to the complement of the deterministic support. -/
theorem gap_image_bijOn (hB : Bᵀ = B) (hA : Aᵀ = A) :
    BijOn (xReal B A) (DomPlus B A) (detLaw B A).supportᶜ := by
  refine ⟨fun h hh => xReal_notMem_support hB hA hh, fun h hh h' hh' e => ?_, fun E hE => ?_⟩
  · rw [← (domPlus_param hB hA hh).2, ← (domPlus_param hB hA hh').2, e]
  · obtain ⟨a, b, -⟩ := gap_forward hB hA hE
    exact ⟨_, a, b⟩

omit [Nonempty n] in
/-- The eigenvalue sum for the self-energy equals its matrix trace form. -/
theorem phiA_eq_phiReal (hA : Aᵀ = A) {u : ℝ} (hu : (1 + u • A).det ≠ 0) :
    phiA (eigList hA) (Fintype.card n) u = phiReal A u := by
  have hAh : (cx A).IsHermitian := real_symmetric_matrix_hermitian A hA
  have h1 := cQA_ofReal_eq_phiA hA hAh u
  rw [← phi_eq_cQA_of_ne hAh (fun i => by exact_mod_cast one_add_eig_ne hAh hu i),
    phi_ofReal] at h1
  exact_mod_cast h1.symm

omit [Nonempty n] in
theorem eigList_eq (hA : Aᵀ = A) (hAh : (cx A).IsHermitian) (i : Fin (Fintype.card n)) :
    eigList hA i = hAh.eigenvalues (Fintype.equivOfCardEq (Fintype.card_fin _) i) := by
  rw [Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply]; rfl

/-- Outside the support, `1 + a m(E)` is nonzero for every eigenvalue a of A. -/
theorem gapD_second (hB : Bᵀ = B) (hA : Aᵀ = A) {E : ℝ} (hE : E ∉ (detLaw B A).support)
    (i : Fin (Fintype.card n)) : 1 + eigList hA i *
      ((Fintype.card p : ℝ) / Fintype.card n * stj (detLaw B A) E) ≠ 0 := by
  have hAh : (cx A).IsHermitian := real_symmetric_matrix_hermitian A hA
  obtain ⟨a, -, c⟩ := gap_forward hB hA hE
  have h1 := a.1.2
  rw [c] at h1
  rw [eigList_eq hA hAh]
  exact one_add_eig_ne hAh h1 _

/-- The self-energy shift computed from the eigenvalue list equals `h(E)`. -/
theorem gapD_point (hB : Bᵀ = B) (hA : Aᵀ = A) {E : ℝ} (hE : E ∉ (detLaw B A).support) :
    E - phiA (eigList hA) (Fintype.card n)
      ((Fintype.card p : ℝ) / Fintype.card n * stj (detLaw B A) E) =
        hReal p A (detLaw B A) E := by
  obtain ⟨a, -, c⟩ := gap_forward hB hA hE
  have h1 := a.1.2
  rw [c] at h1
  rw [hReal, ← phiA_eq_phiReal hA h1]; rfl

/-- Outside the support, the transformed parameter `h(E)` is not in the spectrum of B. -/
theorem gapD_first (hB : Bᵀ = B) (hA : Aᵀ = A) {E : ℝ} (hE : E ∉ (detLaw B A).support) :
    E - phiA (eigList hA) (Fintype.card n)
      ((Fintype.card p : ℝ) / Fintype.card n * stj (detLaw B A) E) ∉ spectrum ℝ B := by
  rw [gapD_point hB hA hE]
  exact (gap_forward hB hA hE).1.1.1

end AnisotropicLocalLaws
