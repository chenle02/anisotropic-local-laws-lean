import AnisotropicLocalLaws.Dyson.EquivalentDerivative
import AnisotropicLocalLaws.Eigenvalues.OutsideLocation
import AnisotropicLocalLaws.LocalLaw.VerticalIncrement

/-! # Exterior estimates and transition-height scales

`outside_bounds` controls Im m and the deterministic resolvents at every positive
height up to τ⁻¹ outside the support. `im_mdet_div_le_gap` compares imaginary parts
at two heights on the same vertical line.
`RigNum` records the transition-height scales and their numerical relations.
-/

open MeasureTheory Filter Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators Topology
open AnisotropicLocalLaws.StieltjesTransform (stieltjes)

namespace AnisotropicLocalLaws

/-! ### Bounds at all heights -/

section Model
variable {p n : ℕ} {B : Matrix (Fin p) (Fin p) ℝ} {A : Matrix (Fin n) (Fin n) ℝ} {τ₀ τ : ℝ}
  {atoms : Finset ℝ} {ι : Type*} {l u : ι → ℝ}

/-- Outside the support and away from atoms, Im m is comparable to
`η / √(κ̂ + η)`, and the deterministic resolvent norm sum is bounded for `0 < η ≤ τ⁻¹`. -/
theorem outside_bounds (H : RegularModel B A τ₀ τ atoms l u) (hn : 2 ≤ n) {τA : ℝ} (hτA : 0 < τA)
    {z : ℂ} (hre : |z.re| ≤ τ⁻¹) (hat : ∀ γ ∈ atoms, τA ≤ |z.re - γ|) (hz : 0 < z.im)
    (hz1 : z.im ≤ τ⁻¹) (hE : z.re ∉ (detLaw B A).support) :
    (olocLo τ₀ τ (tauP τ₀ τ τA) *
        (z.im / √(kapHat (detLaw B A) (tauP τ₀ τ τA) z.re + z.im)) ≤ (mdet B A z).im ∧
      (mdet B A z).im ≤ olocUp τ₀ τ (tauP τ₀ τ τA) *
        (z.im / √(kapHat (detLaw B A) (tauP τ₀ τ τA) z.re + z.im))) ∧
    ‖Mof B z (phi A (mdet B A z))‖ + ‖Rof A (mdet B A z)‖ ≤ olocCM τ₀ τ (tauP τ₀ τ τA) := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have h : z ∈ allEps atoms τ τA (1 + Real.logb n z.im) n := by
    refine ⟨by omega, hre, hat, ?_, hz1⟩
    rw [neg_add_cancel_left, Real.rpow_logb (by linarith) hn1.ne' hz]
  exact (outside_location H hτA h hE).2.2

/-- On a vertical line, `Im m(z) / Im z ≤ 2 Im m(w) / Im w` if the positive height
of w is at most the distance of the real parameter to the deterministic support. -/
theorem im_mdet_div_le_gap (H : RegularModel B A τ₀ τ atoms l u) {z w : ℂ} (hz : 0 < z.im)
    (hw : 0 < w.im) (hre : w.re = z.re)
    (hκ : w.im ≤ Metric.infDist z.re (detLaw B A).support) :
    (mdet B A z).im / z.im ≤ 2 * ((mdet B A w).im / w.im) := by
  have : Nonempty (Fin p) := ⟨⟨0, H.pos.1⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, H.pos.2⟩⟩
  have hrep := mdet_rep H.symm_B H.symm_A
  rw [im_of_rep hrep hz, im_of_rep hrep hw, mul_div_assoc, mul_div_assoc, mul_left_comm,
    stieltjes_im_div_eq _ hz, stieltjes_im_div_eq _ hw]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← integral_const_mul]
  refine integral_mono_ae (integrable_sq_kernel _ _ hz) ((integrable_sq_kernel _ _ hw).const_mul 2) ?_
  filter_upwards [Measure.support_mem_ae (μ := detLaw B A)] with t ht
  have h1 : w.im ≤ |t - z.re| := by
    rw [abs_sub_comm, ← Real.dist_eq]
    exact hκ.trans (Metric.infDist_le_dist_of_mem ht)
  have h2 : w.im ^ 2 ≤ (t - z.re) ^ 2 := by
    rw [← sq_abs (t - z.re)]; exact pow_le_pow_left₀ hw.le h1 2
  have h3 : 0 < w.im ^ 2 := by positivity
  simp only [hre]
  set x := (t - z.re) ^ 2
  rw [← div_eq_mul_inv, le_div_iff₀ (by linarith), inv_mul_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg z.im]

end Model

/-! ### Arithmetic -/

/-- `N = n`, `r = √κ̂`, `h = η₀ = √(r/N)`, `R = √(1/(Nr))`, and `N r³ ≥ 1` (`κ̂ ≥ n^{-2/3}`). -/
structure RigNum (N r h R : ℝ) : Prop where
  N_pos : 0 < N
  r_pos : 0 < r
  r_le : r ≤ 1
  R_pos : 0 < R
  h_eq : h = r * R
  R_sq : N * r * R ^ 2 = 1
  cube : 1 ≤ N * r ^ 3

theorem rigNum_mk {N r : ℝ} (hN : 0 < N) (hr : 0 < r) (hr1 : r ≤ 1) (h3 : 1 ≤ N * r ^ 3) :
    RigNum N r (√(r / N)) (√(1 / (N * r))) := by
  refine ⟨hN, hr, hr1, by positivity, ?_, ?_, h3⟩
  · have e : r / N = r ^ 2 * (1 / (N * r)) := by field_simp
    rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq hr.le]
  · rw [Real.sq_sqrt (by positivity)]; field_simp

section Num
variable {N r h R : ℝ}

theorem RigNum.h_pos (H : RigNum N r h R) : 0 < h := by
  rw [H.h_eq]; exact mul_pos H.r_pos H.R_pos

/-- `R ≤ r`, that is `η₀ ≤ κ̂`. -/
theorem RigNum.R_le (H : RigNum N r h R) : R ≤ r := by
  have h1 := H.R_pos
  have h2 := H.r_pos
  have h3 := H.N_pos
  refine le_of_pow_le_pow_left₀ two_ne_zero h2.le ?_
  have h4 : N * r * R ^ 2 ≤ N * r * r ^ 2 := by rw [H.R_sq]; linarith [H.cube, (by ring : N * r * r ^ 2 = N * r ^ 3)]
  exact le_of_mul_le_mul_left h4 (by positivity)

theorem RigNum.h_le (H : RigNum N r h R) : h ≤ r ^ 2 := by
  rw [H.h_eq, sq]; exact mul_le_mul_of_nonneg_left H.R_le H.r_pos.le

/-- `1/(Nη₀) = R`. -/
theorem RigNum.inv_h (H : RigNum N r h R) : (N * h)⁻¹ = R := by
  have h1 := H.R_pos
  have h2 := H.r_pos
  have h3 := H.N_pos
  rw [H.h_eq]
  refine inv_eq_of_mul_eq_one_right ?_
  linear_combination H.R_sq

/-- The scale relations and `x ≥ c / √(r² + h)` imply `R ≤ √(2/c) √(N⁻¹ x)`. -/
theorem RigNum.step1 (H : RigNum N r h R) {c x : ℝ} (hc : 0 < c) (hx : c / √(r ^ 2 + h) ≤ x) :
    R ≤ √(2 / c) * √(N⁻¹ * x) := by
  have h1 := H.R_pos
  have h2 := H.r_pos
  have h3 := H.N_pos
  have h4 : √(r ^ 2 + h) ≤ 2 * r := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [H.h_le]
  have h5 : c / (2 * r) ≤ x := le_trans
    (div_le_div_of_nonneg_left hc.le (Real.sqrt_pos.mpr (by linarith [H.h_pos, sq_nonneg r])) h4) hx
  rw [← Real.sqrt_mul (by positivity)]
  refine Real.le_sqrt_of_sq_le ?_
  have e : R ^ 2 = 2 / c * (N⁻¹ * (c / (2 * r))) := by
    have := H.R_sq
    field_simp
    linarith
  rw [e]
  gcongr

/-- Above height h, the scale relations and `x ≥ c / √(r² + η)` imply
`1/(Nη) ≤ √(2/c) √(N⁻¹ x)`. -/
theorem RigNum.step2 (H : RigNum N r h R) {c x η : ℝ} (hc : 0 < c) (hη : h ≤ η)
    (hx : c / √(r ^ 2 + η) ≤ x) : (N * η)⁻¹ ≤ √(2 / c) * √(N⁻¹ * x) := by
  have h1 := H.R_pos
  have h2 := H.r_pos
  have h3 := H.N_pos
  have hη0 : 0 < η := H.h_pos.trans_le hη
  have h4 : √(r ^ 2 + η) ≤ 2 * (N * η ^ 2) := by
    rcases le_or_gt η (r ^ 2) with hr | hr
    · have a1 : √(r ^ 2 + η) ≤ 2 * r := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
      have a2 : r ≤ N * η ^ 2 := by
        have a3 : r = N * h ^ 2 := by rw [H.h_eq]; linear_combination -(r * H.R_sq)
        calc r = N * _ := a3
          _ ≤ _ := by gcongr; exact H.h_pos.le
      linarith
    · have hs := Real.sq_sqrt hη0.le
      set s := √η with hsd
      have hs0 : 0 < s := Real.sqrt_pos.mpr hη0
      have a1 : √(r ^ 2 + η) ≤ 2 * s := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
      have a2 : r ≤ s := Real.le_sqrt_of_sq_le hr.le
      have a3 : 1 ≤ N * s ^ 3 := H.cube.trans (by gcongr)
      have a4 : s ≤ N * η ^ 2 := by
        rw [← hs]
        calc s = s * 1 := (mul_one s).symm
          _ ≤ s * (N * s ^ 3) := by gcongr
          _ = _ := by ring
      linarith
  have h5 : c / (2 * (N * η ^ 2)) ≤ x :=
    le_trans (div_le_div_of_nonneg_left hc.le (Real.sqrt_pos.mpr (by positivity)) h4) hx
  rw [← Real.sqrt_mul (by positivity)]
  refine Real.le_sqrt_of_sq_le ?_
  calc ((N * η)⁻¹) ^ 2 = 2 / c * (N⁻¹ * (c / (2 * (N * η ^ 2)))) := by field_simp
    _ ≤ _ := by gcongr

/-- `√(N⁻¹ x) ≤ √C R` if `x ≤ C/r`. -/
theorem RigNum.sqrt_le (H : RigNum N r h R) {C x : ℝ} (hC : 0 ≤ C) (hx : x ≤ C / r) :
    √(N⁻¹ * x) ≤ √C * R := by
  have h1 := H.R_pos
  have h2 := H.r_pos
  have h3 := H.N_pos
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt hC]
  have e : C * R ^ 2 = N⁻¹ * (C / r) := by
    have := H.R_sq
    field_simp
    linear_combination C * this
  rw [e]
  gcongr

/-- `C x/√(r² + x)/x ≤ C/r`. -/
theorem div_sqrt_div_le {C r x : ℝ} (hC : 0 ≤ C) (hr : 0 < r) (hx : 0 < x) :
    C * (x / √(r ^ 2 + x)) / x ≤ C / r := by
  have h1 : r ≤ √(r ^ 2 + x) := Real.le_sqrt_of_sq_le (by linarith)
  have e : C * (x / √(r ^ 2 + x)) / x = C / √(r ^ 2 + x) := by
    have := hr.trans_le h1
    field_simp
  rw [e]
  exact div_le_div_of_nonneg_left hC hr h1

end Num

end AnisotropicLocalLaws
