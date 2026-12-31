import AnisotropicLocalLaws.Dyson.SupportData
import AnisotropicLocalLaws.Edge.EdgeBounds

/-! # Separation of regular edges from atoms

`mass_le_im_stieltjes` bounds a point mass through the imaginary part of its transform.
`edge_atom_separation` separates every atom from a regular edge by a fixed radius.
`edge_atom_separation_detLaw` specializes the separation to the deterministic law.
-/


open MeasureTheory Filter Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators Topology
open AnisotropicLocalLaws.StieltjesTransform (stieltjes)

namespace AnisotropicLocalLaws

section Matrix
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ} {τ₀ τ e he : ℝ} {F : Measure ℝ}

/-- `|m| ≤ y ‖M‖`, `y = p/n`. -/
theorem norm_mdet_le_M [Nonempty p] [Nonempty n] (hB : Bᵀ = B) (hA : Aᵀ = A) {z : ℂ}
    (hz : 0 < z.im) : ‖mdet B A z‖ ≤
      (Fintype.card p : ℝ) / Fintype.card n * ‖Mof B z (phi A (mdet B A z))‖ := by
  have h := congrArg norm (mdet_spec hB hA hz).2
  rw [norm_mul, ninv, norm_inv, Complex.norm_natCast] at h
  rw [h, div_mul_eq_mul_div, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (norm_trace_le _) (by positivity)

/-- The mass of a point is at most `η Im S(γ + iη)`. -/
theorem mass_le_im_stieltjes (F : Measure ℝ) [IsFiniteMeasure F] {z : ℂ} (hz : 0 < z.im) :
    F.real {z.re} ≤ z.im * (stieltjes F z).im := by
  have h1 : ∫ t in ({z.re} : Set ℝ), ((t - z.re) ^ 2 + z.im ^ 2)⁻¹ ∂F ≤
      ∫ t : ℝ, ((t - z.re) ^ 2 + z.im ^ 2)⁻¹ ∂F :=
    setIntegral_le_integral (integrable_sq_kernel F z.re hz)
      (Eventually.of_forall fun t => by positivity)
  rw [integral_singleton, sub_self, smul_eq_mul] at h1
  rw [stieltjes_im_eq F hz]
  calc F.real {z.re} = z.im * (z.im * (F.real {z.re} * (0 ^ 2 + z.im ^ 2)⁻¹)) := by
        field_simp; ring
    _ ≤ _ := by gcongr

/-- `F({γ}) ≤ η ‖M(γ + iη)‖`. -/
theorem atom_mass_le [Nonempty p] [Nonempty n] (hB : Bᵀ = B) (hA : Aᵀ = A)
    (hF : IsSpecMeasure B A F) {z : ℂ} (hz : 0 < z.im) :
    F.real {z.re} ≤ z.im * ‖Mof B z (phi A (mdet B A z))‖ := by
  have := hF.prob
  have hy : (0 : ℝ) < (Fintype.card p : ℝ) / Fintype.card n :=
    div_pos (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast Fintype.card_pos)
  have h1 := (Complex.abs_im_le_norm (mdet B A z)).trans (norm_mdet_le_M hB hA hz)
  rw [im_of_rep hF.rep hz] at h1
  have h2 := le_of_mul_le_mul_left ((le_abs_self _).trans h1) hy
  exact (mass_le_im_stieltjes F hz).trans (mul_le_mul_of_nonneg_left h2 hz.le)

/-- Every atom of the spectral measure is farther than `edgeTau τ₀ τ` from a regular edge. -/
theorem edge_atom_separation (H : EdgeData B A τ₀ τ e he) (hF : IsSpecMeasure B A F) {γ : ℝ}
    (hγ : F {γ} ≠ 0) : edgeTau τ₀ τ < |e - γ| := by
  obtain ⟨hp, hn⟩ := H.nonempty
  have := hF.prob
  have hτ := H.tau_pos
  have hT := edgeTau_pos H.tau0_pos hτ
  by_contra hc
  rw [not_lt, abs_sub_comm] at hc
  have hb : ∀ᶠ η : ℝ in 𝓝[>] 0, F.real {γ} ≤ η * (2 / τ) := by
    filter_upwards [Ioo_mem_nhdsGT hT] with η hη
    have hz : 0 < (⟨γ, η⟩ : ℂ).im := hη.1
    have hze : ‖(⟨γ, η⟩ : ℂ) - e‖ < 2 * edgeTau τ₀ τ := by
      have h1 := Complex.norm_le_abs_re_add_abs_im ((⟨γ, η⟩ : ℂ) - e)
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero,
        abs_of_pos hη.1] at h1
      linarith [hη.2]
    exact (atom_mass_le H.symm_B H.symm_A hF hz).trans
      (mul_le_mul_of_nonneg_left (H.step4 hz hze).1 hη.1.le)
  have hl : Tendsto (fun η : ℝ => η * (2 / τ)) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun η : ℝ => η * (2 / τ)) (𝓝 0) (𝓝 (0 * (2 / τ))) :=
      (continuous_id.mul continuous_const).tendsto 0
    rw [zero_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h0 : F.real {γ} ≤ 0 := ge_of_tendsto hl hb
  refine hγ ?_
  rcases (measureReal_eq_zero_iff (by finiteness)).mp (le_antisymm h0 measureReal_nonneg) with h
  exact h

/-- Every atom of the deterministic law `detLaw B A` lies at distance greater than `edgeTau τ₀ τ`
from a regular edge. -/
theorem edge_atom_separation_detLaw (H : EdgeData B A τ₀ τ e he) {γ : ℝ}
    (hγ : detLaw B A {γ} ≠ 0) : edgeTau τ₀ τ < |e - γ| := by
  obtain ⟨hp, hn⟩ := H.nonempty
  exact edge_atom_separation H ⟨inferInstance, mdet_rep H.symm_B H.symm_A⟩ hγ

end Matrix

end AnisotropicLocalLaws
