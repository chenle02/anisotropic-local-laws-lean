import AnisotropicLocalLaws.Dyson.AdmissibleParameter
import AnisotropicLocalLaws.Stability.Core

/-! # Regular edges and scalar parameter maps

`IsRegularEdge` specifies an admissible critical parameter with nonzero curvature.
`xtilde` and `zt` define the real and complex edge maps.
`zt_ofReal` identifies their values on the real admissible set.
-/


open scoped Matrix Matrix.Norms.L2Operator BigOperators Topology

namespace AnisotropicLocalLaws

open EdgeBranch (pC)
open EdgeCoefficients (cQA)

section Defs
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]

/-- `x(h) = h + n⁻¹ Tr[A (I + m̃(h) A)⁻¹]` for real `h`. -/
noncomputable def xtilde (B : Matrix p p ℝ) (A : Matrix n n ℝ) (h : ℝ) : ℝ :=
  h + (Fintype.card n : ℝ)⁻¹ * Matrix.trace (A * (1 + mtilde n B h • A)⁻¹)

/-- An admissible neighborhood of a critical parameter whose value is `e` and whose
absolute curvature is at least `τ`. -/
structure IsRegularEdge (B : Matrix p p ℝ) (A : Matrix n n ℝ) (τ e he : ℝ) : Prop where
  nhd : Set.Ioo (he - τ) (he + τ) ⊆ admD B A
  value : xtilde B A he = e
  crit : deriv (xtilde B A) he = 0
  curv : τ ≤ |deriv (deriv (xtilde B A)) he|

/-- `m̃(h) = n⁻¹ Tr (B - h I)⁻¹` for complex `h`. -/
noncomputable def mtC (n : Type*) [Fintype n] (B : Matrix p p ℝ) (h : ℂ) : ℂ :=
  ninv n * Matrix.trace (Mof B h 0)

/-- `z(h) = h + φ(m̃(h))` for complex `h`. -/
noncomputable def zt (B : Matrix p p ℝ) (A : Matrix n n ℝ) (h : ℂ) : ℂ := h + phi A (mtC n B h)

end Defs

section Eig
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ}

theorem edge_Mof_zero_eq (B : Matrix p p ℝ) (h : ℂ) : Mof B h 0 = (cx B - h • (1 : Matrix p p ℂ))⁻¹ := by
  rw [Mof, zero_sub, neg_smul, ← sub_eq_add_neg]

/-- `(B + (q - z))⁻¹` depends on `z - q` only. -/
theorem Mof_eq_sub (B : Matrix p p ℝ) (z q : ℂ) : Mof B z q = Mof B (z - q) 0 := by
  rw [Mof, Mof, zero_sub, neg_sub]

omit [DecidableEq n] in
theorem mtC_eq_pC (hB : (cx B).IsHermitian) {h : ℂ}
    (hne : ∀ j, (hB.eigenvalues j : ℂ) - h ≠ 0) :
    mtC n B h = pC (Fintype.card n : ℝ) hB.eigenvalues h := by
  have h1 := EmpiricalMeasure.complex_trace_spectrum (cx B) hB h hne
  rw [mtC, edge_Mof_zero_eq, h1, pC, ninv_eq_ofReal]
  push_cast
  rfl

theorem phi_eq_cQA_of_ne (hA : (cx A).IsHermitian) {u : ℂ}
    (hu : ∀ i, 1 + (hA.eigenvalues i : ℂ) * u ≠ 0) :
    phi A u = cQA (Fintype.card n : ℝ) hA.eigenvalues u := by
  have h := ScalarNetSpectrum.scalarF2_eq_eigen hA (t := u)
    (fun i => by rw [mul_comm]; exact hu i)
  have h1 : phi A u = -ScalarNet.scalarF2 (cx A) u := by
    rw [ScalarNet.scalarF2, neg_neg, phi, ninv_eq_ofReal]; rfl
  rw [h1, h, neg_neg, cQA]
  push_cast
  simp only [mul_comm u]

/-- `1 ≤ |1 + a_i u| ‖(I + uA)⁻¹‖` for every eigenvalue `a_i` of `A`. -/
theorem one_le_eig_mul_Rof (hA : (cx A).IsHermitian) {u : ℂ} (hu : IsUnit (1 + u • cx A)) (i : n) :
    1 ≤ ‖1 + (hA.eigenvalues i : ℂ) * u‖ * ‖Rof A u‖ := by
  set x : n → ℂ := ⇑(hA.eigenvectorBasis i) with hx
  have h1 : cx A *ᵥ x = (hA.eigenvalues i : ℂ) • x := by
    have := hA.mulVec_eigenvectorBasis i
    rw [this]; ext k; simp [hx]
  have h2 : (1 + u • cx A) *ᵥ x = (1 + (hA.eigenvalues i : ℂ) * u) • x := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, h1, smul_smul, add_smul,
      one_smul, mul_comm u]
  have h3 : x = Rof A u *ᵥ ((1 + (hA.eigenvalues i : ℂ) * u) • x) := by
    rw [← h2, Matrix.mulVec_mulVec, Rof,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu), Matrix.one_mulVec]
  have h4 := vectorEnergy_mulVec_le (Rof A u) ((1 + (hA.eigenvalues i : ℂ) * u) • x) ‖Rof A u‖
    (norm_nonneg _) le_rfl
  rw [← h3, vectorEnergy_smul] at h4
  have hpos : 0 < vectorEnergy x := by
    have hne : (hA.eigenvectorBasis i) ≠ 0 := hA.eigenvectorBasis.orthonormal.ne_zero i
    have hne' : x ≠ 0 := fun h0 => hne (by ext k; exact congrFun h0 k)
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hne'
    exact Finset.sum_pos' (fun _ _ => by positivity)
      ⟨k, Finset.mem_univ k, by have := norm_pos_iff.mpr hk; positivity⟩
  have h5 : 1 ≤ (‖1 + (hA.eigenvalues i : ℂ) * u‖ * ‖Rof A u‖) ^ 2 := by
    refine le_of_mul_le_mul_right ?_ hpos
    calc 1 * vectorEnergy x = vectorEnergy x := one_mul _
      _ ≤ _ := h4
      _ = _ := by ring
  exact (one_le_sq_iff₀ (by positivity)).mp h5

/-- `‖(B - h)⁻¹‖ ≤ g⁻¹` when every eigenvalue of `B` is at distance `≥ g > 0` from `h`. -/
theorem norm_Mof_zero_le (hB : (cx B).IsHermitian) {h : ℂ} {g : ℝ} (hg : 0 < g)
    (hgap : ∀ j, g ≤ ‖(hB.eigenvalues j : ℂ) - h‖) :
    IsUnit (cx B - h • (1 : Matrix p p ℂ)) ∧ ‖Mof B h 0‖ ≤ g⁻¹ := by
  obtain ⟨h1, h2⟩ := gap_inverse (cx B) hB h g hg hgap
  exact ⟨h1, by rw [edge_Mof_zero_eq]; exact h2⟩

/-- `x` is the restriction of `z` to `𝒟`. -/
theorem zt_ofReal {h : ℝ} (hh : h ∈ admD B A) :
    mtC n B (h : ℂ) = (mtilde n B h : ℂ) ∧ zt B A (h : ℂ) = (xtilde B A h : ℂ) := by
  have e1 : mtC n B (h : ℂ) = (mtilde n B h : ℂ) := by
    rw [mtC, edge_Mof_zero_eq, ← cx_sub_real_smul, ← cx_inv (isUnit_shift_real hh.1), mtilde, ninv_eq_ofReal]
    push_cast
    simp [Matrix.trace]
  refine ⟨e1, ?_⟩
  have hu : IsUnit (1 + mtilde n B h • A) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hh.2)
  have e2 : cx A * Rof A (mtilde n B h : ℂ) = cx (A * (1 + mtilde n B h • A)⁻¹) := by
    rw [Rof, ← cx_one_add_real_smul, ← cx_inv hu]
    exact (Matrix.map_mul (f := Complex.ofRealHom)).symm
  rw [zt, e1, phi, e2, xtilde, ninv_eq_ofReal]
  push_cast
  simp [Matrix.trace]

end Eig

/-- The complex derivative at a real point of a function that is real near it on the real axis. -/
theorem deriv_ofReal_of_real {f : ℂ → ℂ} {x : ℝ → ℝ} {t : ℝ} (hf : DifferentiableAt ℂ f (t : ℂ))
    (hx : ∀ᶠ s : ℝ in 𝓝 t, f (s : ℂ) = (x s : ℂ)) :
    HasDerivAt x (deriv x t) t ∧ deriv f (t : ℂ) = ((deriv x t : ℝ) : ℂ) := by
  have h1 : HasDerivAt x (deriv f (t : ℂ)).re t :=
    hf.hasDerivAt.real_of_complex.congr_of_eventuallyEq
      (hx.mono fun s hs => (by rw [hs, Complex.ofReal_re] : x s = (f (s : ℂ)).re))
  have h2 : HasDerivAt x (deriv x t) t := h1.differentiableAt.hasDerivAt
  refine ⟨h2, ?_⟩
  have h3 : HasDerivAt (fun s : ℝ => f (s : ℂ)) (deriv f (t : ℂ)) t := hf.hasDerivAt.comp_ofReal
  exact h3.unique (h2.ofReal_comp.congr_of_eventuallyEq hx)

end AnisotropicLocalLaws
