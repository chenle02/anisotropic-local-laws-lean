import AnisotropicLocalLaws.Dyson.LimitingMeasure
import AnisotropicLocalLaws.Dyson.LipschitzTransform
import AnisotropicLocalLaws.Stability.Segments

/-! # Stability for Stieltjes transforms

`IsStieltjesOf` represents a function as a scaled probability Stieltjes transform.
`ResidLe` combines invertibility with a residual bound, and `AdmOn` specifies admissible errors.
`GStableAt` bounds the deviation from the deterministic scalar solution by the residual
along a discrete vertical segment. The definitions also cover sequences of domains.
-/

open MeasureTheory Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator BigOperators
open AnisotropicLocalLaws.StieltjesTransform (stieltjes)
open AnisotropicLocalLaws.EmpiricalMeasure (empiricalMeasure)

namespace AnisotropicLocalLaws

/-! ### Stieltjes transforms of measures of mass `y` -/

/-- `(∫ g)² ≤ ∫ g²` for a probability measure. -/
theorem sq_integral_le_integral_sq {F : Measure ℝ} [IsProbabilityMeasure F] {g : ℝ → ℝ}
    (hg : Integrable g F) (hg2 : Integrable (fun t => g t ^ 2) F) :
    (∫ t, g t ∂F) ^ 2 ≤ ∫ t, g t ^ 2 ∂F := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ∫ t, g t ∂F := ⟨_, rfl⟩
  have h0 : 0 ≤ ∫ t, (g t - c) ^ 2 ∂F := integral_nonneg fun t => sq_nonneg _
  have h1 : ∀ t, (g t - c) ^ 2 = g t ^ 2 - 2 * c * g t + c ^ 2 := fun t => by ring
  have h2 : ∫ t, (g t ^ 2 - 2 * c * g t + c ^ 2) ∂F =
      (∫ t, g t ^ 2 ∂F) - 2 * c * (∫ t, g t ∂F) + c ^ 2 := by
    have i1 : Integrable (fun t => 2 * c * g t) F := hg.const_mul _
    have i2 : Integrable (fun t => g t ^ 2 - 2 * c * g t) F := hg2.sub i1
    have i3 : Integrable (fun _ : ℝ => c ^ 2) F := integrable_const _
    rw [integral_add i2 i3, integral_sub hg2 i1, integral_const_mul, integral_const]
    simp
  simp_rw [h1] at h0
  rw [h2, ← hc] at h0
  rw [← hc]
  nlinarith [sq_nonneg c]

/-- `η |S(z)|² ≤ Im S(z)` for the Stieltjes transform `S` of a probability measure. -/
theorem im_mul_norm_sq_stieltjes_le (F : Measure ℝ) [IsProbabilityMeasure F] {z : ℂ}
    (hz : 0 < z.im) : z.im * ‖stieltjes F z‖ ^ 2 ≤ (stieltjes F z).im := by
  have hk := StieltjesTransform.integrable_stieltjesKernel F hz
  have e : ∀ t : ℝ, ‖((t : ℂ) - z)⁻¹‖ ^ 2 = ((t - z.re) ^ 2 + z.im ^ 2)⁻¹ := by
    intro t
    rw [norm_inv, inv_pow, Complex.sq_norm, normSq_ofReal_sub]
  have hk2 : Integrable (fun t : ℝ => ‖((t : ℂ) - z)⁻¹‖ ^ 2) F :=
    (integrable_sq_kernel F z.re hz).congr (Eventually.of_forall fun t => (e t).symm)
  have h1 : ‖stieltjes F z‖ ≤ ∫ t : ℝ, ‖((t : ℂ) - z)⁻¹‖ ∂F := by
    rw [StieltjesTransform.stieltjes_apply]
    exact norm_integral_le_integral_norm _
  have h2 := sq_integral_le_integral_sq hk.norm hk2
  have h3 : ‖stieltjes F z‖ ^ 2 ≤ (stieltjes F z).im / z.im := by
    rw [stieltjes_im_div_eq F hz]
    calc ‖stieltjes F z‖ ^ 2 ≤ (∫ t : ℝ, ‖((t : ℂ) - z)⁻¹‖ ∂F) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ ∫ t : ℝ, ‖((t : ℂ) - z)⁻¹‖ ^ 2 ∂F := h2
      _ = _ := integral_congr_ae (Eventually.of_forall e)
  rw [le_div_iff₀ hz] at h3
  linarith

/-- On the upper half plane, u is y times the Stieltjes transform of a probability measure. -/
def IsStieltjesOf (y : ℝ) (u : ℂ → ℂ) : Prop :=
  ∃ F : Measure ℝ, IsProbabilityMeasure F ∧ ∀ w : ℂ, 0 < w.im → u w = (y : ℂ) * stieltjes F w

section StieltjesOf
variable {y : ℝ} {u : ℂ → ℂ} {z z' : ℂ}

/-- `Im u > 0` on the upper half plane, for `y > 0`. -/
theorem IsStieltjesOf.im_pos (h : IsStieltjesOf y u) (hy : 0 < y) (hz : 0 < z.im) :
    0 < (u z).im := by
  obtain ⟨F, hF, hu⟩ := h
  have := hF
  rw [im_of_rep hu hz]
  exact mul_pos hy (StieltjesTransform.im_stieltjes_pos F (IsProbabilityMeasure.ne_zero F) hz)

/-- `|u(z)| ≤ y/η`. -/
theorem IsStieltjesOf.norm_le (h : IsStieltjesOf y u) (hy : 0 ≤ y) (hz : 0 < z.im) :
    ‖u z‖ ≤ y / z.im := by
  obtain ⟨F, hF, hu⟩ := h
  have := hF
  exact (norm_le_of_rep hy hu hz).1

/-- `η |u(z)|² ≤ y Im u(z)`. -/
theorem IsStieltjesOf.im_mul_norm_sq_le (h : IsStieltjesOf y u) (hy : 0 ≤ y) (hz : 0 < z.im) :
    z.im * ‖u z‖ ^ 2 ≤ y * (u z).im := by
  obtain ⟨F, hF, hu⟩ := h
  have := hF
  have h1 := im_mul_norm_sq_stieltjes_le F hz
  rw [im_of_rep hu hz, hu z hz, norm_mul, Complex.norm_real, Real.norm_of_nonneg hy, mul_pow]
  nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg y)]

/-- `|u(z) - u(z')| ≤ y |z - z'|/(Im z Im z')` for `z` below `z'` on a vertical line. -/
theorem IsStieltjesOf.lip_vert (h : IsStieltjesOf y u) (hy : 0 ≤ y) (hre : z.re = z'.re)
    (hz : 0 < z.im) (hzz : z.im ≤ z'.im) :
    ‖u z - u z'‖ ≤ y * (‖z - z'‖ * (z.im⁻¹ * z'.im⁻¹)) := by
  have hz' : 0 < z'.im := hz.trans_le hzz
  have h2 := h.norm_le hy hz'
  obtain ⟨F, hF, hu⟩ := h
  have := hF
  have h1 := norm_vert_le_of_rep hy hu hre hz hzz
  have h3 : (u z').im ≤ y / z'.im := (Complex.im_le_norm _).trans h2
  have h4 : ‖z - z'‖ = z'.im - z.im := by
    rw [norm_sub_of_re_eq hre, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hzz)]
  rw [h4]
  calc ‖u z - u z'‖ ≤ (z'.im - z.im) / z.im * (u z').im := h1
    _ ≤ (z'.im - z.im) / z.im * (y / z'.im) :=
        mul_le_mul_of_nonneg_left h3 (div_nonneg (sub_nonneg.mpr hzz) hz.le)
    _ = _ := by field_simp

end StieltjesOf

section Matrix
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ}

/-- For symmetric A and B, m is the Stieltjes transform of a measure of mass `p/n`. -/
theorem isStieltjesOf_mdet [Nonempty p] [Nonempty n] (hB : Bᵀ = B) (hA : Aᵀ = A) :
    IsStieltjesOf ((Fintype.card p : ℝ) / Fintype.card n) (mdet B A) :=
  ⟨detLaw B A, inferInstance, mdet_rep hB hA⟩

/-! ### The residual -/

/-- Both scalar-system matrices are invertible and
`|u - n⁻¹ Tr (B + (φ(u) - z)I)⁻¹| ≤ δ`. -/
def ResidLe (B : Matrix p p ℝ) (A : Matrix n n ℝ) (u z : ℂ) (δ : ℝ) : Prop :=
  IsUnit (1 + u • cx A) ∧ IsUnit (cx B + (phi A u - z) • (1 : Matrix p p ℂ)) ∧
    ‖Resid B A u z‖ ≤ δ

end Matrix

/-! ### Admissible errors and stability -/

/-- On S, δ lies between `N⁻²` and `(log N)⁻¹` and is nonincreasing in height
along each vertical line. -/
def AdmOn (S : Set ℂ) (N : ℕ) (δ : ℂ → ℝ) : Prop :=
  (∀ z ∈ S, (N : ℝ) ^ (-2 : ℝ) ≤ δ z ∧ δ z ≤ (Real.log N)⁻¹) ∧
    ∀ z ∈ S, ∀ w ∈ S, z.re = w.re → z.im ≤ w.im → δ w ≤ δ z

/-- For every Stieltjes transform u of mass `p/n` and every admissible δ,
residual bounds along the discrete segment above z imply
`|u(z) - m(z)| ≤ C₀ δ(z)/(g(z) + √δ(z))`. -/
def GStableAt {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
    (B : Matrix p p ℝ) (A : Matrix n n ℝ) (τ : ℝ) (S : ℕ → Set ℂ) (N : ℕ) (g : ℂ → ℝ)
    (C0 : ℝ) : Prop :=
  ∀ u : ℂ → ℂ, IsStieltjesOf ((Fintype.card p : ℝ) / Fintype.card n) u →
    ∀ δ : ℂ → ℝ, AdmOn (S N) N δ → ∀ z ∈ S N,
      (∀ w ∈ segSet τ S N z, ResidLe B A (u w) w (δ w)) →
        ‖u z - mdet B A z‖ ≤ C0 * δ z / (g z + √(δ z))

/-- The function g is positive on each domain, and a common constant `C₀ ≥ 1`
gives stability on all sufficiently large domains in the sequence. -/
def GStableOn (p : ℕ → ℕ) (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (A : ∀ n, Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (S : ℕ → Set ℂ) (g : ℕ → ℂ → ℝ) : Prop :=
  (∀ n, ∀ z ∈ S n, 0 < g n z) ∧
    ∃ C0 : ℝ, 1 ≤ C0 ∧ ∃ n0 : ℕ, ∀ n, n0 ≤ n → GStableAt (B n) (A n) τ S n (g n) C0

/-- Stability on the spectral strip whose real parts belong to the sets I. -/
def GStable (p : ℕ → ℕ) (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (A : ∀ n, Matrix (Fin n) (Fin n) ℝ) (τ τA : ℝ) (Atoms I : ℕ → Set ℝ) (g : ℕ → ℂ → ℝ) : Prop :=
  GStableOn p B A τ (ThetaStrip τ τA Atoms I) g



end AnisotropicLocalLaws
