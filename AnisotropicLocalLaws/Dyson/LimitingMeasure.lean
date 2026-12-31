import AnisotropicLocalLaws.Stieltjes.MeasureTransform

/-! # Deterministic and empirical Stieltjes representations

`detLaw` selects a compactly supported probability measure representing m.
`detLaw_unique` proves uniqueness among finite representing measures.
`norm_deriv_mdet_le` bounds the scalar derivative by Im m / Im z.
`mn_eq_stieltjes` expresses the empirical transform through the eigenvalues of H.
-/

open MeasureTheory Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator BigOperators
open AnisotropicLocalLaws.StieltjesTransform (stieltjes)
open AnisotropicLocalLaws.EmpiricalMeasure (empiricalMeasure)

namespace AnisotropicLocalLaws

/-! ### Functions that are a constant times a Stieltjes transform -/

section Generic
variable {f : ℂ → ℂ} {y : ℝ} {F : Measure ℝ} [IsFiniteMeasure F] {z z' : ℂ}

omit [IsFiniteMeasure F] in
theorem im_of_rep (hf : ∀ w : ℂ, 0 < w.im → f w = (y : ℂ) * stieltjes F w) (hz : 0 < z.im) :
    (f z).im = y * (stieltjes F z).im := by rw [hf z hz, Complex.im_ofReal_mul]

theorem im_div_le_of_rep (hy : 0 ≤ y)
    (hf : ∀ w : ℂ, 0 < w.im → f w = (y : ℂ) * stieltjes F w)
    (hre : z.re = z'.re) (hz : 0 < z.im) (hzz : z.im ≤ z'.im) :
    (f z').im / z'.im ≤ (f z).im / z.im := by
  rw [im_of_rep hf hz, im_of_rep hf (hz.trans_le hzz), mul_div_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (im_stieltjes_div_le F hre hz hzz) hy

theorem hasDerivAt_of_rep (hf : ∀ w : ℂ, 0 < w.im → f w = (y : ℂ) * stieltjes F w)
    (hz : 0 < z.im) : HasDerivAt f ((y : ℂ) * deriv (stieltjes F) z) z := by
  have h := ((stieltjes_hasDerivAt F hz).differentiableAt.hasDerivAt).const_mul (y : ℂ)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz] with w hw
  exact hf w hw

theorem norm_deriv_le_of_rep (hy : 0 ≤ y)
    (hf : ∀ w : ℂ, 0 < w.im → f w = (y : ℂ) * stieltjes F w) (hz : 0 < z.im) :
    ‖deriv f z‖ ≤ (f z).im / z.im := by
  rw [(hasDerivAt_of_rep hf hz).deriv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hy,
    im_of_rep hf hz, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (norm_stieltjes_deriv_le F hz) hy

theorem norm_vert_le_of_rep (hy : 0 ≤ y)
    (hf : ∀ w : ℂ, 0 < w.im → f w = (y : ℂ) * stieltjes F w)
    (hre : z.re = z'.re) (hz : 0 < z.im) (hzz : z.im ≤ z'.im) :
    ‖f z - f z'‖ ≤ (z'.im - z.im) / z.im * (f z').im := by
  rw [im_of_rep hf (hz.trans_le hzz), hf z hz, hf z' (hz.trans_le hzz), ← mul_sub, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hy]
  linarith [mul_le_mul_of_nonneg_left (norm_stieltjes_vert_le F hre hz hzz) hy]

theorem norm_le_of_rep [IsProbabilityMeasure F] (hy : 0 ≤ y)
    (hf : ∀ w : ℂ, 0 < w.im → f w = (y : ℂ) * stieltjes F w) (hz : 0 < z.im) :
    ‖f z‖ ≤ y / z.im ∧ ‖deriv f z‖ ≤ y / z.im ^ 2 := by
  have h1 : F.real univ = 1 := by simp
  constructor
  · rw [hf z hz, norm_mul, Complex.norm_real, Real.norm_of_nonneg hy, div_eq_mul_inv, ← one_div,
      ← h1]
    exact mul_le_mul_of_nonneg_left (StieltjesTransform.norm_stieltjes_le F hz) hy
  · rw [(hasDerivAt_of_rep hf hz).deriv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hy,
      div_eq_mul_inv, ← one_div, ← h1]
    exact mul_le_mul_of_nonneg_left (norm_stieltjes_deriv_le_mass F hz) hy

end Generic

variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]

/-! ### The measure `F` -/

/-- `F` is a probability measure, compactly supported, and `m(z) = (p/n) ∫ (t - z)⁻¹ F(dt)` on the
upper half plane. -/
def IsDetLaw (B : Matrix p p ℝ) (A : Matrix n n ℝ) (F : Measure ℝ) : Prop :=
  IsProbabilityMeasure F ∧ (∃ R : ℝ, F (Icc (-R) R)ᶜ = 0) ∧ ∀ z : ℂ, 0 < z.im →
    mdet B A z = (((Fintype.card p : ℝ) / Fintype.card n : ℝ) : ℂ) * ∫ t : ℝ, ((t : ℂ) - z)⁻¹ ∂F

/-- A compactly supported probability measure representing m exists for symmetric A and B. -/
theorem exists_isDetLaw [Nonempty p] [Nonempty n] {B : Matrix p p ℝ} {A : Matrix n n ℝ}
    (hB : Bᵀ = B) (hA : Aᵀ = A) : ∃ F, IsDetLaw B A F := by
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  obtain ⟨s, F, R, hF, hR, hs⟩ := DysonExistence.globalDysonExistence
    (v := (show (cx B).IsHermitian from real_symmetric_matrix_hermitian B hB).eigenvalues)
    (d := (show (cx A).IsHermitian from real_symmetric_matrix_hermitian A hA).eigenvalues) hN
  have := hF
  refine ⟨F, hF, ⟨R, hR⟩, fun z hz => ?_⟩
  obtain ⟨h1, h2⟩ := hs z hz
  have hy : 0 < (Fintype.card p : ℝ) / Fintype.card n :=
    div_pos (by exact_mod_cast Fintype.card_pos) hN
  have him : 0 < (s z).im := by
    rw [h2, Complex.im_ofReal_mul]
    exact mul_pos hy (Denominators.stieltjes_im_pos F hR hz)
  have hsol : SolvesDyson B A z (s z) := by
    refine ⟨him, ?_⟩
    rw [trace_Mof_eq_pC (n := n) (real_symmetric_matrix_hermitian B hB)
      (im_sub_phi_pos hA hz him), phi_eq_cQA (real_symmetric_matrix_hermitian A hA) him]
    exact h1
  rw [(existsUnique_solvesDyson hB hA hz).unique (mdet_spec hB hA hz) hsol, h2]
  rfl

open Classical in
/-- A probability measure whose Stieltjes transform is `(n/p)m`, if one exists;
otherwise the Dirac measure at zero. -/
noncomputable def detLaw (B : Matrix p p ℝ) (A : Matrix n n ℝ) : Measure ℝ :=
  if h : ∃ F, IsDetLaw B A F then h.choose else Measure.dirac 0

instance instIsProbabilityMeasureDetLaw (B : Matrix p p ℝ) (A : Matrix n n ℝ) :
    IsProbabilityMeasure (detLaw B A) := by
  unfold detLaw
  split_ifs with h
  · exact h.choose_spec.1
  · infer_instance

section Det
variable [Nonempty p] [Nonempty n] {B : Matrix p p ℝ} {A : Matrix n n ℝ} {z z' : ℂ}

theorem detLaw_spec (hB : Bᵀ = B) (hA : Aᵀ = A) : IsDetLaw B A (detLaw B A) := by
  have h := exists_isDetLaw hB hA
  rw [detLaw, dite_eq_left h]
  exact h.choose_spec

/-- `F` has compact support. -/
theorem detLaw_compact (hB : Bᵀ = B) (hA : Aᵀ = A) :
    ∃ R : ℝ, detLaw B A (Icc (-R) R)ᶜ = 0 := (detLaw_spec hB hA).2.1

/-- **`m(z) = (p/n) ∫ (t - z)⁻¹ F(dt)`** on the upper half plane. -/
theorem mdet_eq_detLaw (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) :
    mdet B A z = (((Fintype.card p : ℝ) / Fintype.card n : ℝ) : ℂ) *
      ∫ t : ℝ, ((t : ℂ) - z)⁻¹ ∂(detLaw B A) := (detLaw_spec hB hA).2.2 z hz

theorem mdet_rep (hB : Bᵀ = B) (hA : Aᵀ = A) :
    ∀ w : ℂ, 0 < w.im → mdet B A w =
      (((Fintype.card p : ℝ) / Fintype.card n : ℝ) : ℂ) * stieltjes (detLaw B A) w :=
  fun _ hw => mdet_eq_detLaw hB hA hw

/-- **`F` is unique**: a finite measure with the transform `(n/p) m` on the upper half plane is
`detLaw B A`. -/
theorem detLaw_unique (hB : Bᵀ = B) (hA : Aᵀ = A) {F : Measure ℝ} [IsFiniteMeasure F]
    (h : ∀ z : ℂ, 0 < z.im → mdet B A z =
      (((Fintype.card p : ℝ) / Fintype.card n : ℝ) : ℂ) * ∫ t : ℝ, ((t : ℂ) - z)⁻¹ ∂F) :
    F = detLaw B A := by
  refine CauchyTransform.measure_eq_of_stieltjes_eq fun z hz => ?_
  have hy : (((Fintype.card p : ℝ) / Fintype.card n : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    have h1 : (0 : ℝ) < Fintype.card p := by exact_mod_cast Fintype.card_pos
    have h2 : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
    positivity
  exact mul_left_cancel₀ hy ((h z hz).symm.trans (mdet_rep hB hA z hz))

/-- The scalar derivative satisfies `|m′(z)| ≤ Im m(z) / Im z`. -/
theorem norm_deriv_mdet_le (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) :
    ‖deriv (mdet B A) z‖ ≤ (mdet B A z).im / z.im :=
  norm_deriv_le_of_rep (by positivity) (mdet_rep hB hA) hz

/-- `m` has a derivative at every point of the upper half plane. -/
theorem mdet_hasDerivAt (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) :
    HasDerivAt (mdet B A) (deriv (mdet B A) z) z :=
  (hasDerivAt_of_rep (mdet_rep hB hA) hz).differentiableAt.hasDerivAt

/-- `|m(z)| ≤ (p/n) / Im z` and `|m′(z)| ≤ (p/n) / (Im z)²`. -/
theorem norm_mdet_le_mass (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) :
    ‖mdet B A z‖ ≤ (Fintype.card p : ℝ) / Fintype.card n / z.im ∧
      ‖deriv (mdet B A) z‖ ≤ (Fintype.card p : ℝ) / Fintype.card n / z.im ^ 2 :=
  norm_le_of_rep (by positivity) (mdet_rep hB hA) hz

/-- `Im m(x + iη)/η` is nonincreasing: the form for two points on one vertical line. -/
theorem im_mdet_div_le (hB : Bᵀ = B) (hA : Aᵀ = A) (hre : z.re = z'.re) (hz : 0 < z.im)
    (hzz : z.im ≤ z'.im) : (mdet B A z').im / z'.im ≤ (mdet B A z).im / z.im :=
  im_div_le_of_rep (by positivity) (mdet_rep hB hA) hre hz hzz

end Det

/-! ### The empirical transform `m_n` -/

section Emp
variable {B : Matrix p p ℝ} {A : Matrix n n ℝ} {z z' : ℂ}

omit [Fintype p] [DecidableEq p] [DecidableEq n] in
/-- `H = B + ZᵀAZ` is symmetric. -/
theorem physH_hermitian (hB : Bᵀ = B) (hA : Aᵀ = A) (Z : Matrix n p ℝ) :
    (cx (B + Zᵀ * A * Z)).IsHermitian :=
  real_symmetric_matrix_hermitian _ (by
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hA, hB, Matrix.mul_assoc])

/-- **`m_n(z) = n⁻¹ Σ_j (λ_j - z)⁻¹`**, `λ_j` the eigenvalues of `H = B + ZᵀAZ`. -/
theorem mn_eq_sum (hB : Bᵀ = B) (hA : Aᵀ = A) (Z : Matrix n p ℝ)
    (hH : (cx (B + Zᵀ * A * Z)).IsHermitian) (hz : 0 < z.im) :
    mn B A z Z = ninv n * ∑ j, ((hH.eigenvalues j : ℂ) - z)⁻¹ := by
  have e : cx B + (cx Z)ᵀ * cx A * cx Z = cx (B + Zᵀ * A * Z) := by
    ext i j
    simp [Matrix.mul_apply]
  rw [mn, blk11_J_eq_G hB hA hz, e, EmpiricalMeasure.complex_trace_spectrum _ hH z
    fun i => StieltjesTransform.stieltjesKernel_ne_zero hz _]

/-- `m_n` is `p/n` times the Stieltjes transform of the empirical spectral distribution of `H`. -/
theorem mn_eq_stieltjes [Nonempty p] (hB : Bᵀ = B) (hA : Aᵀ = A) (Z : Matrix n p ℝ)
    (hH : (cx (B + Zᵀ * A * Z)).IsHermitian) :
    ∀ w : ℂ, 0 < w.im → mn B A w Z = (((Fintype.card p : ℝ) / Fintype.card n : ℝ) : ℂ) *
      stieltjes (empiricalMeasure hH.eigenvalues) w := by
  intro w hw
  have hp : (Fintype.card p : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [mn_eq_sum hB hA Z hH hw, EmpiricalMeasure.stieltjes_empiricalMeasure, ninv]
  push_cast
  field_simp

variable [Nonempty p]

end Emp

end AnisotropicLocalLaws
