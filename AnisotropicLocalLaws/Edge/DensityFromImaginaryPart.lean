import AnisotropicLocalLaws.Component.RegularBulk
import AnisotropicLocalLaws.Dyson.BoundaryValues

/-! # Density bounds from boundary imaginary parts

`m_limit_of_h_limit` obtains a Stieltjes boundary limit from the parameter limit.
`density_of_imh_limit` bounds the density below when the parameter has positive imaginary part.
`regBulk_density_lower` applies this bound on trimmed regular bulk intervals.
-/

open MeasureTheory Filter Set
open scoped Matrix Matrix.Norms.L2Operator Topology

namespace AnisotropicLocalLaws

open AnisotropicLocalLaws.EdgeBranch (pC)

/-- A density lower bound depending on the boundary imaginary part,
the matrix norm bounds, and the energy bound. -/
noncomputable def gapDensityLow (ω τ τ₀ : ℝ) : ℝ :=
  τ₀ / Real.pi * imhLow (ω / 2) τ τ₀

/-- A parameter limit in the open upper half-plane gives a vertical Stieltjes boundary limit. -/
theorem m_limit_of_h_limit {p n : Type*} [Fintype p] [Fintype n]
    [DecidableEq p] [DecidableEq n] [Nonempty p] [Nonempty n]
    {B : Matrix p p ℝ} {A : Matrix n n ℝ} (hB : Bᵀ = B) (hA : Aᵀ = A)
    {E : ℝ} {h₀ : ℂ}
    (hh : Tendsto (fun η : ℝ => hdet B A ((E : ℂ) + (η : ℂ) * Complex.I))
      (𝓝[>] 0) (𝓝 h₀)) (him : 0 < h₀.im) :
    Tendsto (fun η : ℝ => mdet B A ((E : ℂ) + (η : ℂ) * Complex.I))
      (𝓝[>] 0) (𝓝 (mBdry B A E)) := by
  have hBh : (cx B).IsHermitian := real_symmetric_matrix_hermitian B hB
  have hnz : ∀ j, (hBh.eigenvalues j : ℂ) - h₀ ≠ 0 := by
    intro j hj
    have := congrArg Complex.im hj
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.zero_im] at this
    linarith
  have hc := (DysonExistence.pC_differentiableAt
    (N := (Fintype.card n : ℝ)) (v := hBh.eigenvalues) hnz).continuousAt
  have hm : Tendsto (fun η : ℝ => mdet B A ((E : ℂ) + (η : ℂ) * Complex.I))
      (𝓝[>] 0) (𝓝 (pC (Fintype.card n : ℝ) hBh.eigenvalues h₀)) := by
    refine (hc.tendsto.comp hh).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η hη
    have hz : 0 < ((E : ℂ) + (η : ℂ) * Complex.I).im := by simpa using hη
    have hs := mdet_spec hB hA hz
    have ht := trace_Mof_eq_pC (n := n) hBh (im_sub_phi_pos hA hz hs.1)
    rw [← hs.2] at ht
    exact ht.symm
  have heq : mBdry B A E = pC (Fintype.card n : ℝ) hBh.eigenvalues h₀ := hm.limUnder_eq
  rw [heq]
  exact hm

/-- Under bounded matrix norms and aspect ratio, a lower bound on the boundary parameter
imaginary part gives a Stieltjes limit and a density lower bound. -/
theorem density_of_imh_limit {ω τ τ₀ : ℝ}
    (hω : 0 < ω) (hω1 : ω ≤ 1) (hτ : 0 < τ) (h0 : 0 < τ₀) (h01 : τ₀ ≤ 1) :
    ∀ {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
      [Nonempty p] [Nonempty n] {B : Matrix p p ℝ} {A : Matrix n n ℝ},
      Bᵀ = B → Aᵀ = A → ‖cx A‖ ≤ τ₀⁻¹ → ‖cx B‖ ≤ τ₀⁻¹ →
      τ₀ ≤ (Fintype.card p : ℝ) / Fintype.card n →
      (Fintype.card p : ℝ) / Fintype.card n ≤ τ₀⁻¹ →
      ∀ {E : ℝ} {h₀ : ℂ}, |E| ≤ τ⁻¹ →
        Tendsto (fun η : ℝ => hdet B A ((E : ℂ) + (η : ℂ) * Complex.I))
          (𝓝[>] 0) (𝓝 h₀) → ω ≤ h₀.im →
        Tendsto (fun η : ℝ => mdet B A ((E : ℂ) + (η : ℂ) * Complex.I))
          (𝓝[>] 0) (𝓝 (mBdry B A E)) ∧
        gapDensityLow ω τ τ₀ ≤ rhoDet B A E := by
  intro p n _ _ _ _ _ _ B A hB hA hnA hnB hy0 hy E h₀ hE hh him
  have hm := m_limit_of_h_limit hB hA hh (hω.trans_le him)
  have hhi := (Complex.continuous_im.tendsto _).comp hh
  have hev : ∀ᶠ η : ℝ in 𝓝[>] 0,
      imhLow (ω / 2) τ τ₀ ≤ (mdet B A ((E : ℂ) + (η : ℂ) * Complex.I)).im := by
    filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr hτ),
      hhi.eventually_const_lt (show ω / 2 < h₀.im by linarith)] with η hη hi
    have hz : 0 < ((E : ℂ) + (η : ℂ) * Complex.I).im := by simpa using hη.1
    have hzτ : ‖(E : ℂ) + (η : ℂ) * Complex.I‖ ≤ 2 * τ⁻¹ := by
      calc _ ≤ |E| + η := by simpa using (edge_point E η).2.2 0 hη.1
        _ ≤ _ := by linarith [hη.2]
    exact (Imh_criterion hB hA h0 h01 hnA hnB hy0 hy (half_pos hω)
      (by linarith) hτ hz hzτ hi.le).2
  have hlo : imhLow (ω / 2) τ τ₀ ≤ (mBdry B A E).im :=
    ge_of_tendsto ((Complex.continuous_im.tendsto _).comp hm) hev
  have hnp : τ₀ ≤ (Fintype.card n : ℝ) / Fintype.card p := by
    have hp : (0 : ℝ) < Fintype.card p := by exact_mod_cast Fintype.card_pos
    have hn : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
    have := inv_anti₀ (div_pos hp hn) hy
    simpa only [inv_inv, inv_div] using this
  refine ⟨hm, ?_⟩
  unfold gapDensityLow rhoDet
  rw [div_mul_eq_div_div_swap]
  exact mul_le_mul (div_le_div_of_nonneg_right hnp Real.pi_pos.le) hlo
    (imhLow_pos (half_pos hω) hτ h0).le (by positivity)

/-- The density has a positive lower bound on a trimmed regular bulk interval within the
energy cutoff, under the stated norm and aspect ratio bounds. -/
theorem regBulk_density_lower {τ τ₀ : ℝ} (hτ : 0 < τ) (h0 : 0 < τ₀) (h01 : τ₀ ≤ 1) :
    ∀ {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
      [Nonempty p] [Nonempty n] {B : Matrix p p ℝ} {A : Matrix n n ℝ},
      Bᵀ = B → Aᵀ = A → ‖cx A‖ ≤ τ₀⁻¹ → ‖cx B‖ ≤ τ₀⁻¹ →
      τ₀ ≤ (Fintype.card p : ℝ) / Fintype.card n →
      (Fintype.card p : ℝ) / Fintype.card n ≤ τ₀⁻¹ →
      ∀ {l u : ℝ} {c : ℝ → ℝ}, RegBulk B A l u τ c →
        ∀ {τ' E : ℝ}, 0 < τ' → E ∈ Ibulk l u τ' → |E| ≤ τ⁻¹ →
          gapDensityLow (min (c τ') 1) τ τ₀ ≤ rhoDet B A E := by
  intro p n _ _ _ _ _ _ B A hB hA hnA hnB hy0 hy l u c hreg τ' E ht hE hEt
  obtain ⟨h₀, hh, hi⟩ := hreg.boundary τ' ht E hE
  have hh' : Tendsto (fun η : ℝ => hdet B A ((E : ℂ) + (η : ℂ) * Complex.I))
      (𝓝[>] 0) (𝓝 h₀) := by
    have hz : ∀ η : ℝ, (E : ℂ) + (η : ℂ) * Complex.I = (⟨E, η⟩ : ℂ) := by
      intro η
      apply Complex.ext <;> simp
    simpa only [hdet, hz] using hh
  exact (density_of_imh_limit (lt_min (hreg.pos _ ht) one_pos) (min_le_right _ _)
    hτ h0 h01 hB hA hnA hnB hy0 hy hEt hh' ((min_le_left _ _).trans hi)).2

end AnisotropicLocalLaws
