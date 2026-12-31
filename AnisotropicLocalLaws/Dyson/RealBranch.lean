import AnisotropicLocalLaws.Dyson.IntervalInDomain
import AnisotropicLocalLaws.Eigenvalues.AtomGap
import AnisotropicLocalLaws.Stability.Core

/-! # Real and complex forms of the Dyson parameter map

`xReal` combines the real parameter with its self-energy.
`DomPlus` is the admissible domain where the derivative is positive.
`extZC_hasDerivAt` proves a real derivative at most one on the admissible domain.
`IsLimitLaw` states a probability-measure representation of the scalar solution.
-/

open MeasureTheory Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]

/-- `φ(u) = n⁻¹ Tr (A (I + uA)⁻¹)` for real `u`. -/
noncomputable def phiReal (A : Matrix n n ℝ) (u : ℝ) : ℝ :=
  (Fintype.card n : ℝ)⁻¹ * Matrix.trace (A * (1 + u • A)⁻¹)

/-- `x(h) = h + n⁻¹ Tr (A (I + m̃(h) A)⁻¹)`. -/
noncomputable def xReal (B : Matrix p p ℝ) (A : Matrix n n ℝ) (h : ℝ) : ℝ := h + phiReal A (mtilde n B h)

/-- `𝒟₊ = {h ∈ 𝒟 : x'(h) > 0}`. -/
def DomPlus (B : Matrix p p ℝ) (A : Matrix n n ℝ) : Set ℝ :=
  {h | h ∈ admD B A ∧ 0 < deriv (xReal B A) h}

/-- `m̃(h)` for complex `h`. -/
noncomputable def extMtC (n : Type*) [Fintype n] (B : Matrix p p ℝ) (h : ℂ) : ℂ :=
  ninv n * Matrix.trace (Mof B h 0)

/-- `z(h) = h + φ(m̃(h))` for complex `h`. -/
noncomputable def extZC (B : Matrix p p ℝ) (A : Matrix n n ℝ) (h : ℂ) : ℂ := h + phi A (extMtC n B h)

theorem cx_nonsing_inv (M : Matrix p p ℝ) : (cx M)⁻¹ = cx M⁻¹ := by
  have h1 : (cx M).det = (M.det : ℂ) := (Complex.ofRealHom.map_det M).symm
  have h2 : (cx M).adjugate = cx M.adjugate := (Complex.ofRealHom.map_adjugate M).symm
  ext i j
  rw [Matrix.inv_def, Matrix.inv_def, h1, h2, Ring.inverse_eq_inv', Ring.inverse_eq_inv']
  simp [cx]

omit [Fintype p] in
/-- The shift in the form of `Mof`. -/
theorem shift_eq_cx (B : Matrix p p ℝ) (h : ℝ) :
    cx B + (0 - (h : ℂ)) • (1 : Matrix p p ℂ) = cx (B - h • 1) := by
  rw [cx_sub_real_smul, zero_sub, neg_smul, ← sub_eq_add_neg]

omit [DecidableEq p] in
theorem trace_cx (M : Matrix p p ℝ) : Matrix.trace (cx M) = ((Matrix.trace M : ℝ) : ℂ) := by
  simp [Matrix.trace, cx]

omit [DecidableEq n] in
theorem extMtC_ofReal (B : Matrix p p ℝ) (h : ℝ) : extMtC n B (h : ℂ) = (mtilde n B h : ℂ) := by
  rw [extMtC, Mof, shift_eq_cx, cx_nonsing_inv, trace_cx, ninv_eq_ofReal, mtilde]; push_cast; rfl

theorem phi_ofReal (A : Matrix n n ℝ) (u : ℝ) : phi A (u : ℂ) = (phiReal A u : ℂ) := by
  have h : cx A * cx (1 + u • A)⁻¹ = cx (A * (1 + u • A)⁻¹) :=
    (Matrix.map_mul (f := Complex.ofRealHom)).symm
  rw [phi, Rof, ← cx_one_add_real_smul, cx_nonsing_inv, h, trace_cx, ninv_eq_ofReal, phiReal]; push_cast; rfl

theorem extZC_ofReal (B : Matrix p p ℝ) (A : Matrix n n ℝ) (h : ℝ) :
    extZC B A (h : ℂ) = (xReal B A h : ℂ) := by
  rw [extZC, extMtC_ofReal, phi_ofReal, xReal]; push_cast; rfl

/-- `𝒟` in terms of the complex matrices. -/
theorem mem_admD_iff {B : Matrix p p ℝ} {A : Matrix n n ℝ} {h : ℝ} :
    h ∈ admD B A ↔ IsUnit (cx B + (0 - (h : ℂ)) • (1 : Matrix p p ℂ)) ∧
      IsUnit (1 + extMtC n B (h : ℂ) • cx A) := by
  have e : h ∉ spectrum ℝ B ↔ IsUnit (B - h • (1 : Matrix p p ℝ)) := by
    rw [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one, ← IsUnit.neg_iff, neg_sub]
  rw [extMtC_ofReal, ← cx_one_add_real_smul, shift_eq_cx, isUnit_cx_iff_real, isUnit_cx_iff_real,
    ← e, Matrix.isUnit_iff_isUnit_det (1 + _), isUnit_iff_ne_zero]; rfl

theorem Mof_shift (B : Matrix p p ℝ) (z q : ℂ) : Mof B z q = Mof B (z - q) 0 := by
  rw [Mof, Mof, zero_sub, neg_sub]

/-! ### Derivatives -/

theorem trace_hasDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ℂ → Matrix ι ι ℂ}
    {f' : Matrix ι ι ℂ} {x : ℂ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t => Matrix.trace (f t)) (Matrix.trace f') x :=
  (LinearMap.toContinuousLinearMap (Matrix.traceLinearMap ι ℂ ℂ)).hasFDerivAt.comp_hasDerivAt x hf

omit [DecidableEq n] in
theorem extMtC_hasDerivAt (B : Matrix p p ℝ) {h : ℂ}
    (hU : IsUnit (cx B + (0 - h) • (1 : Matrix p p ℂ))) :
    HasDerivAt (extMtC n B) (ninv n * Matrix.trace (Mof B h 0 * Mof B h 0)) h := by
  have h1 : HasDerivAt (fun w : ℂ => cx B + (0 - w) • (1 : Matrix p p ℂ))
      ((-1 : ℂ) • (1 : Matrix p p ℂ)) h :=
    (((hasDerivAt_id h).const_sub 0).smul_const (1 : Matrix p p ℂ)).const_add (cx B)
  have h2 := matrix_inverse_hasDerivAt h1 hU
  have h3 := (trace_hasDerivAt h2).const_mul (ninv n)
  refine h3.congr_deriv ?_
  congr 2
  simp [Mof]

theorem phi_hasDerivAt (A : Matrix n n ℝ) {u : ℂ} (hU : IsUnit (1 + u • cx A)) :
    HasDerivAt (phi A) (-(ninv n * Matrix.trace (cx A * Rof A u * (cx A * Rof A u)))) u := by
  have h1 : HasDerivAt (fun w : ℂ => 1 + w • cx A) ((1 : ℂ) • cx A) u :=
    ((hasDerivAt_id u).smul_const (cx A)).const_add 1
  have h2 := (matrix_inverse_hasDerivAt h1 hU).const_mul (cx A)
  have h3 := (trace_hasDerivAt h2).const_mul (ninv n)
  refine h3.congr_deriv ?_
  rw [← mul_neg, ← Matrix.trace_neg]
  congr 2
  simp [Rof, mul_assoc]

/-- For real symmetric `B` and real `h`, `(B - h)⁻¹` is Hermitian. -/
theorem Mof_real_herm {B : Matrix p p ℝ} (hB : Bᵀ = B) (h : ℝ) :
    (Mof B (h : ℂ) 0)ᴴ = Mof B (h : ℂ) 0 := by
  rw [Mof, Matrix.conjTranspose_nonsing_inv]
  congr 1
  simp [real_symmetric_matrix_hermitian B hB]

/-- For real symmetric `A` and real `u`, `A (I + uA)⁻¹` is Hermitian. -/
theorem ARof_real_herm {A : Matrix n n ℝ} (hA : Aᵀ = A) {u : ℝ}
    (hU : IsUnit (1 + (u : ℂ) • cx A)) : (cx A * Rof A u)ᴴ = cx A * Rof A u := by
  have hAH : (cx A)ᴴ = cx A := real_symmetric_matrix_hermitian A hA
  have hR : (Rof A (u : ℂ))ᴴ = Rof A u := by
    rw [Rof, Matrix.conjTranspose_nonsing_inv]
    congr 1
    simp [hAH]
  have h1 : (1 + (u : ℂ) • cx A) * Rof A u = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hU)
  have h2 : Rof A u * (1 + (u : ℂ) • cx A) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hU)
  have hc : cx A * (1 + (u : ℂ) • cx A) = (1 + (u : ℂ) • cx A) * cx A := by
    simp [mul_add, add_mul]
  rw [Matrix.conjTranspose_mul, hR, hAH]
  calc Rof A u * cx A = Rof A u * (cx A * (1 + (u : ℂ) • cx A)) * Rof A u := by
        rw [mul_assoc, mul_assoc, h1, mul_one]
    _ = cx A * Rof A u := by rw [hc, ← mul_assoc, h2, one_mul]

/-- At a real admissible parameter, the complex Dyson map has a real derivative
at most one. -/
theorem extZC_hasDerivAt {B : Matrix p p ℝ} {A : Matrix n n ℝ} (hB : Bᵀ = B) (hA : Aᵀ = A) {h : ℝ}
    (hh : h ∈ admD B A) : ∃ s : ℝ, HasDerivAt (extZC B A) (s : ℂ) (h : ℂ) ∧ s ≤ 1 := by
  obtain ⟨h1, h2⟩ := mem_admD_iff.mp hh
  have hd1 := extMtC_hasDerivAt (n := n) B h1
  have hd2 := phi_hasDerivAt A h2
  have hd := (hasDerivAt_id (h : ℂ)).add (hd2.comp (h : ℂ) hd1)
  have e1 : Matrix.trace (Mof B (h : ℂ) 0 * Mof B (h : ℂ) 0) = (hs2 (Mof B (h : ℂ) 0) : ℂ) := by
    rw [← trace_mul_conjTranspose_eq, Mof_real_herm hB]
  rw [extMtC_ofReal] at h2 hd
  have e2 : Matrix.trace (cx A * Rof A (mtilde n B h : ℂ) * (cx A * Rof A (mtilde n B h : ℂ))) =
      (hs2 (cx A * Rof A (mtilde n B h : ℂ)) : ℂ) := by
    rw [← trace_mul_conjTranspose_eq, ARof_real_herm hA h2]
  rw [e1, e2, ninv_eq_ofReal] at hd
  refine ⟨1 - ((Fintype.card n : ℝ)⁻¹ * hs2 (cx A * Rof A (mtilde n B h : ℂ))) *
    ((Fintype.card n : ℝ)⁻¹ * hs2 (Mof B (h : ℂ) 0)), ?_, ?_⟩
  · refine hd.congr_deriv ?_
    push_cast; ring
  · have := mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (Fintype.card n)))
      (hs2_nonneg (cx A * Rof A (mtilde n B h : ℂ))))
      (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (Fintype.card n)))
      (hs2_nonneg (Mof B (h : ℂ) 0)))
    linarith

/-- The derivative of the real function `x` is that of `z(h)`. -/
theorem xReal_hasDerivAt {B : Matrix p p ℝ} {A : Matrix n n ℝ} {h s : ℝ}
    (hs : HasDerivAt (extZC B A) (s : ℂ) (h : ℂ)) : HasDerivAt (xReal B A) s h := by
  have h1 := hs.real_of_complex
  have e : (fun x : ℝ => (extZC B A (x : ℂ)).re) = xReal B A := by
    funext x; rw [extZC_ofReal, Complex.ofReal_re]
  rw [e, Complex.ofReal_re] at h1
  exact h1

/-! ### The limiting measure -/

/-- F is a probability measure representing m as `(p/n)` times its Stieltjes transform
on the upper half-plane, in the Marchenko–Pastur and Silverstein–Bai formulation. -/
def IsLimitLaw (B : Matrix p p ℝ) (A : Matrix n n ℝ) (F : Measure ℝ) : Prop :=
  IsProbabilityMeasure F ∧ ∀ z : ℂ, 0 < z.im → mdet B A z =
    (((Fintype.card p : ℝ) / Fintype.card n : ℝ) : ℂ) * ∫ t, ((t : ℂ) - z)⁻¹ ∂F

end AnisotropicLocalLaws
