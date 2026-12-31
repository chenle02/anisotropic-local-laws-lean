import AnisotropicLocalLaws.Dyson.ExistsUnique
import AnisotropicLocalLaws.Stieltjes.PoissonLowerBound

/-! # Regular bulk intervals

`RegBulk` requires positive imaginary boundary values of h inside an interval.
`ThetaBulk` defines the associated complex domain.
`bulk_im_h` gives a positive lower bound on Im h, and `bulk_bounds` combines it with
assumed deterministic estimates to bound M, R and the imaginary parts of m and h.
-/

open MeasureTheory Filter Set
open scoped Topology Matrix Matrix.Norms.L2Operator

namespace AnisotropicLocalLaws

variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]

/-- `I_{k,τ'} = [l_k + τ', u_k - τ']` for the component `(l, u) = (l_k, u_k)`. -/
def Ibulk (l u τ' : ℝ) : Set ℝ := Icc (l + τ') (u - τ')

/-- Bulk regularity: the interval has length at least τ, and on every trimmed interval
h has boundary values whose imaginary parts are bounded below by a positive constant c τ'. -/
structure RegBulk (B : Matrix p p ℝ) (A : Matrix n n ℝ) (l u τ : ℝ) (c : ℝ → ℝ) : Prop where
  length : τ ≤ u - l
  pos : ∀ τ', 0 < τ' → 0 < c τ'
  boundary : ∀ τ', 0 < τ' → ∀ E ∈ Ibulk l u τ', ∃ h₀ : ℂ,
    Tendsto (fun η : ℝ => (⟨E, η⟩ : ℂ) - phi A (mdet B A ⟨E, η⟩)) (𝓝[>] 0) (𝓝 h₀) ∧ c τ' ≤ h₀.im

/-- The domain `Θ̃^bulk_k(τ, τ')`. -/
def ThetaBulk (l u τ τ' : ℝ) : Set ℂ :=
  {z | |z.re| ≤ τ⁻¹ ∧ z.re ∈ Ibulk l u τ' ∧ 0 < z.im ∧ z.im ≤ τ⁻¹}

/-- The lower bound `ω = ½ min{c(τ'/2), τ'}` for Im h in the bulk. -/
noncomputable def omegaB (c : ℝ → ℝ) (τ' : ℝ) : ℝ := 1 / 2 * min (c (τ' / 2)) τ'

/-- `|z| ≤ 2τ⁻¹` on `Θ̃^bulk_k(τ, τ')`. -/
theorem ThetaBulk.norm_le {l u τ τ' : ℝ} {z : ℂ} (hz : z ∈ ThetaBulk l u τ τ') :
    ‖z‖ ≤ 2 * τ⁻¹ := by
  obtain ⟨h1, -, h3, h4⟩ := hz
  have h := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_pos h3] at h
  linarith

/-- For a regular bulk interval and `0 < τ' < 1`, the constant ω lies in `(0, 1]`. -/
theorem omegaB_mem {B : Matrix p p ℝ}
    {A : Matrix n n ℝ} {l u τ τ' : ℝ} {c : ℝ → ℝ} (hreg : RegBulk B A l u τ c) (h0 : 0 < τ')
    (h1 : τ' < 1) : 0 < omegaB c τ' ∧ omegaB c τ' ≤ 1 := by
  refine ⟨mul_pos (by norm_num) (lt_min (hreg.pos _ (by positivity)) h0), ?_⟩
  rw [omegaB]; linarith [min_le_right (c (τ' / 2)) τ']

section Analytic
variable [Nonempty p] [Nonempty n] {B : Matrix p p ℝ} {A : Matrix n n ℝ}

/-- `m` is holomorphic on the upper half plane. -/
theorem mdet_differentiableOn (hB : Bᵀ = B) (hA : Aᵀ = A) :
    DifferentiableOn ℂ (mdet B A) GlobalSolution.upper := by
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  refine (DysonExistence.sDyson_differentiableOn
    (v := (show (cx B).IsHermitian from real_symmetric_matrix_hermitian B hB).eigenvalues)
    (d := (show (cx A).IsHermitian from real_symmetric_matrix_hermitian A hA).eigenvalues)
    hN).congr fun z hz => ?_
  obtain ⟨him, hsol, -, -⟩ := DysonExistence.sDyson_spec
    (v := (show (cx B).IsHermitian from real_symmetric_matrix_hermitian B hB).eigenvalues)
    (d := (show (cx A).IsHermitian from real_symmetric_matrix_hermitian A hA).eigenvalues) hN hz
  have h := mdet_spec hB hA hz
  exact Denominators.dyson_unique hN hz ((solvesDyson_iff hB hA hz h.1).mp h) hsol
    h.1 him

/-- `q = φ(m)` is holomorphic on the upper half plane. -/
theorem phi_mdet_differentiableOn (hB : Bᵀ = B) (hA : Aᵀ = A) :
    DifferentiableOn ℂ (fun z => phi A (mdet B A z)) GlobalSolution.upper := by
  have hAh : (cx A).IsHermitian := real_symmetric_matrix_hermitian A hA
  have h : DifferentiableOn ℂ (fun z => EdgeCoefficients.cQA (Fintype.card n : ℝ) hAh.eigenvalues
      (mdet B A z)) GlobalSolution.upper := fun z hz =>
    (DysonExistence.cQA_differentiableAt fun i =>
      one_add_real_mul_ne (mdet_spec hB hA hz).1 _).comp_differentiableWithinAt z
        (mdet_differentiableOn hB hA z hz)
  exact h.congr fun z hz => phi_eq_cQA hAh (mdet_spec hB hA hz).1

/-- For a regular bulk interval and positive Im z, `Im h(z) ≥ omegaB c τ'`
when Re z belongs to the interval trimmed by τ'. -/
theorem bulk_im_h (hB : Bᵀ = B) (hA : Aᵀ = A) {l u τ τ' : ℝ} {c : ℝ → ℝ} (hτ' : 0 < τ')
    (hreg : RegBulk B A l u τ c) {z : ℂ} (hz : 0 < z.im) (hE : z.re ∈ Ibulk l u τ') :
    omegaB c τ' ≤ (z - phi A (mdet B A z)).im := by
  have h2 : 0 < τ' / 2 := by positivity
  have hc := hreg.pos _ h2
  have hqi : ∀ w ∈ GlobalSolution.upper, 0 ≤ (-phi A (mdet B A w)).im := fun w hw => by
    rw [Complex.neg_im]
    linarith [phi_im_nonpos hA (mdet_spec hB hA hw).1]
  have hω1 : omegaB c τ' ≤ τ' / 2 := by
    rw [omegaB]; linarith [min_le_right (c (τ' / 2)) τ']
  have hω2 : omegaB c τ' ≤ c (τ' / 2) / 2 := by
    rw [omegaB]; linarith [min_le_left (c (τ' / 2)) τ']
  have hv := hqi z hz
  rw [Complex.neg_im] at hv
  rw [Complex.sub_im]
  by_cases hη : z.im ≤ τ' / 2
  · have hsub : ∀ t ∈ Icc (z.re - τ' / 2) (z.re + τ' / 2), t ∈ Ibulk l u (τ' / 2) := fun t ht =>
      ⟨by linarith [hE.1, ht.1], by linarith [hE.2, ht.2]⟩
    have key := poisson_boundary_le (phi_mdet_differentiableOn hB hA).neg hqi
      (measurableSet_Icc (a := z.re - τ' / 2) (b := z.re + τ' / 2)) hc.le
      (fun t ht => by
        obtain ⟨h₀, hlim, hle⟩ := hreg.boundary _ h2 t (hsub t ht)
        refine ⟨h₀.im, ?_, hle⟩
        have e1 : Tendsto (fun η : ℝ => ((⟨t, η⟩ : ℂ) - phi A (mdet B A ⟨t, η⟩)).im - η) (𝓝[>] 0)
            (𝓝 (h₀.im - 0)) :=
          ((Complex.continuous_im.tendsto _).comp hlim).sub
            (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
        rw [sub_zero] at e1
        refine e1.congr fun η => ?_
        simp) hz z.re
    rw [integral_poisson_window hz h2.le] at key
    have hat : Real.pi / 4 ≤ Real.arctan (τ' / 2 / z.im) := by
      rw [← Real.arctan_one]
      exact Real.arctan_mono ((one_le_div hz).mpr hη)
    have h1 : (1 : ℝ) / 2 ≤ 2 / Real.pi * Real.arctan (τ' / 2 / z.im) := by
      calc (1 : ℝ) / 2 = 2 / Real.pi * (Real.pi / 4) := by field_simp; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left hat (by positivity)
    have h3 := (mul_le_mul_of_nonneg_left h1 hc.le).trans key
    have h4 : c (τ' / 2) * (1 / 2) ≤ -(phi A (mdet B A z)).im := h3
    linarith
  · linarith [not_le.mp hη]

/-- On the bulk domain, combine bounds on h and m and a resolvent criterion to obtain
`‖M‖ + ‖R‖ ≤ C`, `ω ≤ Im h ≤ 4τ₀⁻²(1 + 2τ⁻¹)` and `c₁ ≤ Im m ≤ 1/(τ₀ω)`. -/
theorem bulk_bounds (hB : Bᵀ = B) (hA : Aᵀ = A) {l u τ τ' τ₀ C c₁ : ℝ} {c : ℝ → ℝ}
    (hτ' : 0 < τ') (hτ₀ : 0 < τ₀)
    (hy : (Fintype.card p : ℝ) / Fintype.card n ≤ τ₀⁻¹) (hreg : RegBulk B A l u τ c) {z : ℂ}
    (hz : z ∈ ThetaBulk l u τ τ')
    (hh : ‖z - phi A (mdet B A z)‖ ≤ 4 * (τ₀ ^ 2)⁻¹ * (1 + ‖z‖))
    (hm : ‖mdet B A z‖ ≤
      (Fintype.card p : ℝ) / Fintype.card n / (z - phi A (mdet B A z)).im)
    (hcrit : omegaB c τ' ≤ (z - phi A (mdet B A z)).im →
      ‖Mof B z (phi A (mdet B A z))‖ + ‖Rof A (mdet B A z)‖ ≤ C ∧ c₁ ≤ (mdet B A z).im) :
    ‖Mof B z (phi A (mdet B A z))‖ + ‖Rof A (mdet B A z)‖ ≤ C ∧
      (omegaB c τ' ≤ (z - phi A (mdet B A z)).im ∧
        (z - phi A (mdet B A z)).im ≤ 4 * (τ₀ ^ 2)⁻¹ * (1 + 2 * τ⁻¹)) ∧
      (c₁ ≤ (mdet B A z).im ∧ (mdet B A z).im ≤ 1 / (τ₀ * omegaB c τ')) := by
  have hω := bulk_im_h hB hA hτ' hreg hz.2.2.1 hz.2.1
  have hω0 : 0 < omegaB c τ' :=
    mul_pos (by norm_num) (lt_min (hreg.pos _ (by positivity)) hτ')
  obtain ⟨h1, h2⟩ := hcrit hω
  refine ⟨h1, ⟨hω, ?_⟩, h2, ?_⟩
  · refine (Complex.im_le_norm _).trans (hh.trans ?_)
    exact mul_le_mul_of_nonneg_left (by linarith [ThetaBulk.norm_le hz]) (by positivity)
  · refine (Complex.im_le_norm _).trans (hm.trans ?_)
    calc _ ≤ τ₀⁻¹ / omegaB c τ' := div_le_div₀ (by positivity) hy hω0 hω
      _ = _ := by rw [one_div, mul_inv, div_eq_mul_inv]

end Analytic

end AnisotropicLocalLaws
