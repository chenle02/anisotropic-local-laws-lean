import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import AnisotropicLocalLaws.Dyson.IntervalInDomain
import AnisotropicLocalLaws.LinearAlgebra.RankFactor
import AnisotropicLocalLaws.Probability.NetArguments

/-! # Ridge matrices and coercive resolvents

`IsRoot` describes a symmetric invertible square root of the covariance.
`ridgeQ` defines the regularized inverse, and `ridgeQ_eq` expresses it by conjugating
an inverse with the inverse square root.
`coercive_resolvent` proves invertibility and a norm bound below a quadratic form bound.
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder BigOperators

namespace AnisotropicLocalLaws

section Quad
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `λ_min(M)`: the least point of the spectrum of a real matrix. -/
noncomputable def lamMin (M : Matrix ι ι ℝ) : ℝ := sInf (spectrum ℝ M)

omit [DecidableEq ι] in
/-- The energy of a real vector. -/
theorem vectorEnergy_ofReal (x : ι → ℝ) : vectorEnergy (fun i => (x i : ℂ)) = x ⬝ᵥ x := by
  simp only [vectorEnergy, dotProduct, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact Finset.sum_congr rfl fun i _ => sq _

omit [DecidableEq ι] in
theorem en_ofReal_sq (x : ι → ℝ) : en (fun i => (x i : ℂ)) ^ 2 = x ⬝ᵥ x := by
  rw [en_sq, vectorEnergy_ofReal]

/-- `|Mx|² ≤ ‖M‖² |x|²` for real `M`, `x`, with the norm of the complex matrix. -/
theorem mulVec_sq_le {κ : Type*} [Fintype κ] (M : Matrix κ ι ℝ) (x : ι → ℝ) :
    (M *ᵥ x) ⬝ᵥ (M *ᵥ x) ≤ ‖cx M‖ ^ 2 * (x ⬝ᵥ x) := by
  have e : (fun i => ((M *ᵥ x) i : ℂ)) = cx M *ᵥ fun i => (x i : ℂ) := by
    ext i; simp [Matrix.mulVec, dotProduct]
  rw [← en_ofReal_sq, ← en_ofReal_sq, ← mul_pow, e]
  exact pow_le_pow_left₀ (en_nonneg _) (en_mulVec_le _ _) 2

/-- `x·Mx ≤ ‖M‖ |x|²`. -/
theorem quad_le_norm (M : Matrix ι ι ℝ) (x : ι → ℝ) : x ⬝ᵥ (M *ᵥ x) ≤ ‖cx M‖ * (x ⬝ᵥ x) := by
  have e : ((x ⬝ᵥ (M *ᵥ x) : ℝ) : ℂ) =
      (fun i => (x i : ℂ)) ⬝ᵥ (cx M *ᵥ fun i => (x i : ℂ)) := by
    simp [Matrix.mulVec, dotProduct]
  have h := (norm_dotProduct_le_en (fun i => (x i : ℂ)) (cx M *ᵥ fun i => (x i : ℂ))).trans
    (mul_le_mul_of_nonneg_left (en_mulVec_le (cx M) _) (en_nonneg _))
  rw [← e, Complex.norm_real, Real.norm_eq_abs] at h
  refine (le_abs_self _).trans (h.trans (le_of_eq ?_))
  rw [← en_ofReal_sq]; ring

/-- `λ_min(M) |x|² ≤ x·Mx` for symmetric `M`. -/
theorem lamMin_quad {M : Matrix ι ι ℝ} (hM : Mᵀ = M) (x : ι → ℝ) :
    lamMin M * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x) :=
  (lamMin_iff hM _).mp
    (fun _ ht => csInf_le (Matrix.finite_real_spectrum (A := M)).bddBelow ht) x

/-- `c ≤ λ_min(M)` if `c |x|² ≤ x·Mx` for all real `x`. -/
theorem le_lamMin [Nonempty ι] {M : Matrix ι ι ℝ} (hM : Mᵀ = M) {c : ℝ}
    (h : ∀ x : ι → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x)) : c ≤ lamMin M := by
  have hs : M.IsHermitian := hM
  exact le_csInf ⟨_, hs.eigenvalues_mem_spectrum_real (Classical.arbitrary ι)⟩
    ((lamMin_iff hM c).mpr h)

/-- `-‖A₋‖ |x|² ≤ x·Ax`, `A₋` the negative part of the symmetric matrix `A`. -/
theorem negPart_quad {M : Matrix ι ι ℝ} (hM : Mᵀ = M) (x : ι → ℝ) :
    -(‖cx M⁻‖ * (x ⬝ᵥ x)) ≤ x ⬝ᵥ (M *ᵥ x) := by
  have hs : IsSelfAdjoint M := hM
  have h1 : M⁺ - M⁻ = M := CFC.posPart_sub_negPart M hs
  have h2 : 0 ≤ x ⬝ᵥ (M⁺ *ᵥ x) := by
    have := (Matrix.nonneg_iff_posSemidef.mp (CFC.posPart_nonneg M)).dotProduct_mulVec_nonneg x
    rwa [star_trivial] at this
  have h3 := quad_le_norm M⁻ x
  have h4 : x ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ (M⁺ *ᵥ x) - x ⬝ᵥ (M⁻ *ᵥ x) := by
    rw [← dotProduct_sub, ← Matrix.sub_mulVec, h1]
  linarith

omit [DecidableEq ι] in
/-- A lower bound of the real quadratic form passes to complex vectors. -/
theorem cx_quad_ge {M : Matrix ι ι ℝ} {c : ℝ} (h : ∀ x : ι → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x))
    (v : ι → ℂ) : c * vectorEnergy v ≤ (star v ⬝ᵥ (cx M *ᵥ v)).re := by
  have h1 := h fun i => (v i).re
  have h2 := h fun i => (v i).im
  have e1 : vectorEnergy v = (fun i => (v i).re) ⬝ᵥ (fun i => (v i).re) +
      (fun i => (v i).im) ⬝ᵥ (fun i => (v i).im) := by
    simp only [vectorEnergy, dotProduct, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have e2 : (star v ⬝ᵥ (cx M *ᵥ v)).re = (fun i => (v i).re) ⬝ᵥ (M *ᵥ fun i => (v i).re) +
      (fun i => (v i).im) ⬝ᵥ (M *ᵥ fun i => (v i).im) := by
    simp only [Matrix.mulVec, dotProduct, Complex.re_sum, Complex.mul_re, Complex.im_sum,
      Complex.mul_im, Matrix.map_apply, Complex.ofReal_re, Complex.ofReal_im, Pi.star_apply,
      Complex.star_def, Complex.conj_re, Complex.conj_im, zero_mul, sub_zero, add_zero,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [e1, e2, mul_add]
  exact add_le_add h1 h2

/-- If `c |x|² ≤ x·Mx` for all real x, then for `|z| < c` the matrix `M - zI`
is invertible and `‖(M - zI)⁻¹‖ ≤ (c - |z|)⁻¹`. -/
theorem coercive_resolvent {M : Matrix ι ι ℝ} {c : ℝ}
    (h : ∀ x : ι → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x)) {z : ℂ} (hz : ‖z‖ < c) :
    IsUnit (cx M - z • (1 : Matrix ι ι ℂ)) ∧
      ‖(cx M - z • (1 : Matrix ι ι ℂ))⁻¹‖ ≤ (c - ‖z‖)⁻¹ := by
  have hc : 0 < c - ‖z‖ := sub_pos.mpr hz
  have en_star : ∀ v : ι → ℂ, en (star v) = en v := fun v => by
    rw [← Real.sqrt_sq (en_nonneg (star v)), ← Real.sqrt_sq (en_nonneg v), en_sq, en_sq]
    simp [vectorEnergy]
  have key : ∀ v : ι → ℂ, (c - ‖z‖) * en v ≤ en ((cx M - z • (1 : Matrix ι ι ℂ)) *ᵥ v) := by
    intro v
    rcases (en_nonneg v).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]; exact en_nonneg _
    have h1 := cx_quad_ge h v
    have h2 : star v ⬝ᵥ ((cx M - z • (1 : Matrix ι ι ℂ)) *ᵥ v) =
        star v ⬝ᵥ (cx M *ᵥ v) - z * (star v ⬝ᵥ v) := by
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul]
    have h3 := norm_dotProduct_le_en (star v) ((cx M - z • (1 : Matrix ι ι ℂ)) *ᵥ v)
    have h4 := norm_dotProduct_le_en (star v) v
    rw [en_star] at h3 h4
    have h5 : (z * (star v ⬝ᵥ v)).re ≤ ‖z‖ * (en v * en v) :=
      (Complex.re_le_norm _).trans (by rw [norm_mul]; gcongr)
    have h6 := (Complex.re_le_norm _).trans h3
    rw [h2, Complex.sub_re] at h6
    rw [← en_sq] at h1
    refine le_of_mul_le_mul_left ?_ h0
    nlinarith
  have hU : IsUnit (cx M - z • (1 : Matrix ι ι ℂ)) := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro v w hvw
    have h1 := key (v - w)
    rw [Matrix.mulVec_sub, sub_eq_zero.mpr hvw] at h1
    have h2 : en (0 : ι → ℂ) = 0 := by simp [en]
    rw [h2] at h1
    have h3 : en (v - w) = 0 := le_antisymm (by
      by_contra hc'
      exact absurd h1 (not_le.mpr (mul_pos hc (not_le.mp hc')))) (en_nonneg _)
    have h4 : vectorEnergy (v - w) = 0 := by rw [← en_sq, h3]; norm_num
    funext i
    have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg ‖(v - w) i‖).mp h4 i
      (Finset.mem_univ i)
    exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h5))
  refine ⟨hU, matrix_norm_le_of_energy _ _ (inv_nonneg.mpr hc.le) fun v => ?_⟩
  have h1 := key ((cx M - z • (1 : Matrix ι ι ℂ))⁻¹ *ᵥ v)
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hU),
    Matrix.one_mulVec, ← le_inv_mul_iff₀ hc] at h1
  rw [← en_sq, ← en_sq, ← mul_pow]
  exact pow_le_pow_left₀ (en_nonneg _) h1 2

/-- `(M - z)⁻¹` is complex differentiable at every `z` where `M - z` is invertible. -/
theorem resolvent_hasDerivAt (M : Matrix ι ι ℂ) {z : ℂ} (hz : IsUnit (M - z • (1 : Matrix ι ι ℂ))) :
    HasDerivAt (fun w : ℂ => (M - w • (1 : Matrix ι ι ℂ))⁻¹)
      ((M - z • 1)⁻¹ * (M - z • 1)⁻¹) z := by
  have h1 : HasDerivAt (fun w : ℂ => M - w • (1 : Matrix ι ι ℂ)) (-((1 : ℂ) • 1)) z :=
    ((hasDerivAt_id z).smul_const (1 : Matrix ι ι ℂ)).const_sub M
  refine (matrix_inverse_hasDerivAt h1 hz).congr_deriv ?_
  simp

end Quad

section Ridge
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {Sg Sh V : Matrix p p ℝ} {A : Matrix n n ℝ}

/-- Sh is a symmetric invertible square root of Sg. -/
structure IsRoot (Sg Sh : Matrix p p ℝ) : Prop where
  symm : Shᵀ = Sh
  sq : Sh * Sh = Sg
  unit : IsUnit Sh

omit [DecidableEq n] in
/-- For a positive definite `Σ`, the positive square root `Σ^{1/2}` satisfies `IsRoot`. -/
theorem isRoot_sqrt (h : Sg.PosDef) : IsRoot Sg (CFC.sqrt Sg) := by
  have h0 : 0 ≤ Sg := Matrix.nonneg_iff_posSemidef.mpr h.posSemidef
  have h1 : CFC.sqrt Sg * CFC.sqrt Sg = Sg := CFC.sqrt_mul_sqrt_self Sg h0
  refine ⟨(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Sg)).1, h1, ?_⟩
  exact isUnit_of_mul_isUnit_left (h1 ▸ h.isUnit)

/-- `B_V = Σ^{-1/2} V Σ^{-1/2}`. -/
noncomputable def ridgeB (Sh V : Matrix p p ℝ) : Matrix p p ℝ := Sh⁻¹ * V * Sh⁻¹

/-- `Q_V = (Σ^{1/2} Zᵀ A Z Σ^{1/2} + V)⁻¹`. -/
noncomputable def ridgeQ (Sh V : Matrix p p ℝ) (A : Matrix n n ℝ) (Z : Matrix n p ℝ) :
    Matrix p p ℝ := (Sh * Zᵀ * A * Z * Sh + V)⁻¹

/-- The deterministic inverse `(V + qΣ)⁻¹`. -/
noncomputable def ridgeQbar (Sg V : Matrix p p ℝ) (q : ℝ) : Matrix p p ℝ := (V + q • Sg)⁻¹

omit [DecidableEq n] in
theorem IsRoot.inv_mul (h : IsRoot Sg Sh) : Sh⁻¹ * Sh = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h.unit)

theorem IsRoot.mul_inv (h : IsRoot Sg Sh) : Sh * Sh⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h.unit)

theorem IsRoot.inv_symm (h : IsRoot Sg Sh) : (Sh⁻¹)ᵀ = Sh⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, h.symm]

/-- `Σ⁻¹ = Σ^{-1/2} Σ^{-1/2}`. -/
theorem IsRoot.inv_sq (h : IsRoot Sg Sh) : Sh⁻¹ * Sh⁻¹ = Sg⁻¹ := by
  rw [← h.sq, Matrix.mul_inv_rev]

theorem ridgeB_symm (h : IsRoot Sg Sh) (hV : Vᵀ = V) : (ridgeB Sh V)ᵀ = ridgeB Sh V := by
  rw [ridgeB, Matrix.transpose_mul, Matrix.transpose_mul, h.inv_symm, hV, mul_assoc]

/-- `Σ^{1/2} (X + B_V) Σ^{1/2} = Σ^{1/2} X Σ^{1/2} + V`. -/
theorem conj_add_ridgeB (h : IsRoot Sg Sh) (X : Matrix p p ℝ) :
    Sh * (X + ridgeB Sh V) * Sh = Sh * X * Sh + V := by
  have e : Sh * (Sh⁻¹ * V * Sh⁻¹) * Sh = (Sh * Sh⁻¹) * V * (Sh⁻¹ * Sh) := by
    simp only [mul_assoc]
  rw [mul_add, add_mul, ridgeB, e, h.mul_inv, h.inv_mul, one_mul, mul_one]

/-- Inversion of `Sh * X * Sh` gives `Sh⁻¹ * X⁻¹ * Sh⁻¹`. -/
theorem inv_conj (Sh X : Matrix p p ℝ) : (Sh * X * Sh)⁻¹ = Sh⁻¹ * X⁻¹ * Sh⁻¹ := by
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, mul_assoc]

omit [DecidableEq n] in
/-- `Σ^{1/2} H_V Σ^{1/2} = Σ^{1/2} ZᵀAZ Σ^{1/2} + V`, where `H_V = B_V + ZᵀAZ`. -/
theorem ridge_identity (h : IsRoot Sg Sh) (Z : Matrix n p ℝ) :
    Sh * (ridgeB Sh V + Zᵀ * A * Z) * Sh = Sh * Zᵀ * A * Z * Sh + V := by
  rw [add_comm (ridgeB Sh V), conj_add_ridgeB h]
  simp only [Matrix.mul_assoc]

omit [DecidableEq n] in
/-- `Q_V = Σ^{-1/2} (B_V + ZᵀAZ)⁻¹ Σ^{-1/2}`. -/
theorem ridgeQ_eq (h : IsRoot Sg Sh) (Z : Matrix n p ℝ) :
    ridgeQ Sh V A Z = Sh⁻¹ * (ridgeB Sh V + Zᵀ * A * Z)⁻¹ * Sh⁻¹ := by
  rw [ridgeQ, ← ridge_identity h, inv_conj]

/-- `(V + qΣ)⁻¹ = Σ^{-1/2} (B_V + qI)⁻¹ Σ^{-1/2}`. -/
theorem ridgeQbar_eq (h : IsRoot Sg Sh) (q : ℝ) :
    ridgeQbar Sg V q = Sh⁻¹ * (ridgeB Sh V + q • 1)⁻¹ * Sh⁻¹ := by
  have e : V + q • Sg = Sh * (ridgeB Sh V + q • 1) * Sh := by
    rw [add_comm (ridgeB Sh V), conj_add_ridgeB h, Matrix.mul_smul, Matrix.smul_mul, mul_one, h.sq,
      add_comm]
  rw [ridgeQbar, e, inv_conj]

/-- `|Σ^{1/2} w|² ≤ ‖Σ‖ |w|²`. -/
theorem IsRoot.mulVec_sq_le (h : IsRoot Sg Sh) (w : p → ℝ) :
    (Sh *ᵥ w) ⬝ᵥ (Sh *ᵥ w) ≤ ‖cx Sg‖ * (w ⬝ᵥ w) := by
  have e : (Sh *ᵥ w) ⬝ᵥ (Sh *ᵥ w) = w ⬝ᵥ (Sg *ᵥ w) := by
    rw [← h.sq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec w, ← Matrix.mulVec_transpose,
      h.symm]
  rw [e]
  exact quad_le_norm Sg w

/-- The quadratic form of `B_V`: `λ_min(V) ‖Σ‖⁻¹ |x|² ≤ x·B_V x`. -/
theorem ridgeB_quad (h : IsRoot Sg Sh) (hV : Vᵀ = V) (hV0 : 0 ≤ lamMin V) (x : p → ℝ) :
    lamMin V * ‖cx Sg‖⁻¹ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (ridgeB Sh V *ᵥ x) := by
  set w := Sh⁻¹ *ᵥ x with hw
  have e1 : Sh *ᵥ w = x := by rw [hw, Matrix.mulVec_mulVec, h.mul_inv, Matrix.one_mulVec]
  have e2 : x ⬝ᵥ (ridgeB Sh V *ᵥ x) = w ⬝ᵥ (V *ᵥ w) := by
    rw [ridgeB, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x,
      ← Matrix.mulVec_transpose, h.inv_symm]
  have h1 := h.mulVec_sq_le w
  rw [e1] at h1
  have hw0 : 0 ≤ w ⬝ᵥ w := by rw [← en_ofReal_sq]; positivity
  have h2 : ‖cx Sg‖⁻¹ * (x ⬝ᵥ x) ≤ w ⬝ᵥ w := by
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left hw0 (inv_mul_le_one_of_le₀ le_rfl (norm_nonneg _))
  rw [e2, mul_assoc]
  exact (mul_le_mul_of_nonneg_left h2 hV0).trans (lamMin_quad hV w)

/-- The norm condition `‖A₋‖ ‖Z‖² ≤ ‖A₋‖ (1 + √y)² + τ` on a single matrix. -/
def RidgeNorm (A : Matrix n n ℝ) (y τ : ℝ) (Z : Matrix n p ℝ) : Prop :=
  ‖cx A⁻‖ * ‖cx Z‖ ^ 2 ≤ ‖cx A⁻‖ * (1 + √y) ^ 2 + τ

/-- Ridge positivity and the norm condition give the quadratic form bound
`τ |x|² ≤ x·(B_V + ZᵀAZ)x`. -/
theorem ridge_quad (h : IsRoot Sg Sh) (hV : Vᵀ = V) (hV0 : 0 ≤ lamMin V) (hA : Aᵀ = A)
    {y τ : ℝ} (hpos : 2 * τ ≤ lamMin V * ‖cx Sg‖⁻¹ - ‖cx A⁻‖ * (1 + √y) ^ 2)
    {Z : Matrix n p ℝ} (hZ : RidgeNorm A y τ Z) (x : p → ℝ) :
    τ * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((ridgeB Sh V + Zᵀ * A * Z) *ᵥ x) := by
  have h1 := ridgeB_quad h hV hV0 x
  have h2 := negPart_quad hA (Z *ᵥ x)
  have h3 := mul_le_mul_of_nonneg_left (mulVec_sq_le Z x) (norm_nonneg (cx A⁻))
  have e : x ⬝ᵥ ((Zᵀ * A * Z) *ᵥ x) = (Z *ᵥ x) ⬝ᵥ (A *ᵥ (Z *ᵥ x)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x,
      Matrix.vecMul_transpose]
  have hx : 0 ≤ x ⬝ᵥ x := by rw [← en_ofReal_sq]; positivity
  have h4 : τ ≤ lamMin V * ‖cx Sg‖⁻¹ - ‖cx A⁻‖ * ‖cx Z‖ ^ 2 := by
    unfold RidgeNorm at hZ; linarith
  have h5 := mul_le_mul_of_nonneg_right h4 hx
  rw [Matrix.add_mulVec, dotProduct_add, e]
  linarith

omit [Fintype p] [DecidableEq p] [DecidableEq n] in
theorem physH_symm {B : Matrix p p ℝ} (hB : Bᵀ = B) (hA : Aᵀ = A) (Z : Matrix n p ℝ) :
    (B + Zᵀ * A * Z)ᵀ = B + Zᵀ * A * Z := by
  rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, hB, hA,
    Matrix.transpose_transpose, Matrix.mul_assoc]

end Ridge
end AnisotropicLocalLaws
