import AnisotropicLocalLaws.LocalLaw.OutsidePoint

/-! # Deterministic resolvent bounds at small spectral heights

`rigErr` and `psiPt` define the improved exterior scale and the usual control scale.
`rig_high` compares these scales above the transition height.
`rig_low` transfers bilinear error bounds from two higher points to smaller heights,
assuming separation of the empirical spectrum from the real parameter.
-/

open Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section Forms
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]

omit [DecidableEq p] [DecidableEq n] in
theorem en_rv {ι : Type*} [Fintype ι] (x : ι → ℝ) : en (rv x) = √(∑ a, x a ^ 2) := by
  rw [← Standing.energy_rv, ← en_sq, Real.sqrt_sq (en_nonneg _)]

theorem norm_rv_form_le (M : Matrix (Idx p n) (Idx p n) ℂ) (x y : Idx p n → ℝ) :
    ‖rv x ⬝ᵥ (M *ᵥ rv y)‖ ≤ ‖M‖ * (√(∑ a, x a ^ 2) * √(∑ a, y a ^ 2)) := by
  rw [← en_rv, ← en_rv]
  calc _ ≤ en (rv x) * en (M *ᵥ rv y) := norm_dotProduct_le_en _ _
    _ ≤ en (rv x) * (‖M‖ * en (rv y)) :=
        mul_le_mul_of_nonneg_left (en_mulVec_le _ _) (en_nonneg _)
    _ = _ := by ring

omit [DecidableEq p] [DecidableEq n] in
/-- `uᵀ (Im M) u = Im (uᵀ M u)` for real `u`. -/
theorem form_imaginaryPart (M : Matrix (Idx p n) (Idx p n) ℂ) (x : Idx p n → ℝ) :
    rv x ⬝ᵥ (matrixImaginaryPart M *ᵥ rv x) = ((rv x ⬝ᵥ (M *ᵥ rv x)).im : ℂ) := by
  have h1 : rv x ⬝ᵥ (Mᴴ *ᵥ rv x) = star (rv x ⬝ᵥ (M *ᵥ rv x)) := by
    rw [← Matrix.star_dotProduct_star, Matrix.star_mulVec, star_rv, ← Matrix.dotProduct_mulVec]
  rw [matrixImaginaryPart, Matrix.smul_mulVec, dotProduct_smul, Matrix.sub_mulVec,
    dotProduct_sub, h1, smul_eq_mul, Complex.star_def, Complex.sub_conj]
  field_simp
  push_cast
  ring

theorem im_form_le (M : Matrix (Idx p n) (Idx p n) ℂ) (x : Idx p n → ℝ) :
    (rv x ⬝ᵥ (M *ᵥ rv x)).im ≤
      ‖matrixImaginaryPart M‖ * (√(∑ a, x a ^ 2) * √(∑ a, x a ^ 2)) := by
  have h := norm_rv_form_le (matrixImaginaryPart M) x x
  rw [form_imaginaryPart, Complex.norm_real] at h
  exact (Real.le_norm_self _).trans h

end Forms

/-- `√(Im m(z)/(nη))`. -/
noncomputable def rigErr {p n : ℕ} (B : Matrix (Fin p) (Fin p) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (z : ℂ) : ℝ := √((n : ℝ)⁻¹ * ((mdet B A z).im / z.im))

/-- The control scale `Ψ(z) = √(Im m(z)/(nη)) + 1/(nη)`. -/
noncomputable def psiPt {p n : ℕ} (B : Matrix (Fin p) (Fin p) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (z : ℂ) : ℝ := rigErr B A z + ((n : ℝ) * z.im)⁻¹

/-- The common bound `K` of `‖A‖, ‖B‖, ‖M‖, ‖R‖, |z|, p/n, n/p`. -/
noncomputable def rigK (τ₀ τ τ' : ℝ) : ℝ := 1 + olocCM τ₀ τ τ' + τ₀⁻¹ + 2 * τ⁻¹

/-- `Q`: `Im J_uu(E + iκ̂/2) ≤ T Q (χ + √κ̂) ‖u‖²`. -/
noncomputable def rigQ (τ₀ τ τ' : ℝ) : ℝ :=
  3 + √(olocUp τ₀ τ τ') + 40 * rigK τ₀ τ τ' ^ 11 * olocUp τ₀ τ τ'

/-- The constant in the small-height bilinear resolvent error bound. -/
noncomputable def rigS (τ₀ τ τ' : ℝ) : ℝ :=
  (4 * rigQ τ₀ τ τ' + (2 + √(olocUp τ₀ τ τ')) +
    piDerC τ₀ (olocCM τ₀ τ τ') * (1 + 2 * olocUp τ₀ τ τ')) * (1 + √(2 / olocLo τ₀ τ τ'))

/-- Bounds on two quadratic forms control the product of their square roots,
with the distance and scale factors specified by `RigNum`. -/
theorem RigNum.first {N r h R T Q χ d a b sx sy : ℝ} (H : RigNum N r h R) (hT : 0 ≤ T)
    (hQ : 0 ≤ Q) (hχ : 0 ≤ χ) (hd : d ≤ h) (hsx : 0 ≤ sx) (hsy : 0 ≤ sy)
    (ha : a ≤ T * Q * (χ + r) * sx ^ 2) (hb : b ≤ T * Q * (χ + r) * sy ^ 2) :
    d * (4 / r ^ 2) * (√a * √b) ≤ T * (4 * Q * (χ + R)) * (sx * sy) := by
  have hr0 := H.r_pos
  have hR0 := H.R_pos
  have hh0 := H.h_pos
  have hb0 : 0 ≤ T * Q * (χ + r) := by positivity
  have q : ∀ {a s : ℝ}, 0 ≤ s → a ≤ T * Q * (χ + r) * s ^ 2 → √a ≤ √(T * Q * (χ + r)) * s :=
    fun hs hv => by
      refine (Real.sqrt_le_sqrt hv).trans (le_of_eq ?_)
      rw [Real.sqrt_mul hb0, Real.sqrt_sq hs]
  have h3 := mul_le_mul (q hsx ha) (q hsy hb) (Real.sqrt_nonneg _) (by positivity)
  have h4 : h * (4 / r ^ 2) * (T * Q * (χ + r)) ≤ T * (4 * Q * (χ + R)) := by
    have e : h * (4 / r ^ 2) * (T * Q * (χ + r)) = T * (4 * Q * (R / r * χ + R)) := by
      rw [H.h_eq]; field_simp
    have h6 : R / r * χ ≤ χ := mul_le_of_le_one_left hχ ((div_le_one hr0).mpr H.R_le)
    rw [e]
    gcongr
  calc _ ≤ h * (4 / r ^ 2) * (√(T * Q * (χ + r)) * sx * (√(T * Q * (χ + r)) * sy)) := by gcongr
    _ = h * (4 / r ^ 2) * (√(T * Q * (χ + r)) * √(T * Q * (χ + r))) * (sx * sy) := by ring
    _ = h * (4 / r ^ 2) * (T * Q * (χ + r)) * (sx * sy) := by rw [Real.mul_self_sqrt hb0]
    _ ≤ _ := mul_le_mul_of_nonneg_right h4 (mul_nonneg hsx hsy)

/-- Three nonnegative error terms combine into a multiple of `(χ + E)s` when
`R ≤ tE` and the remaining coefficients satisfy the stated sign conditions. -/
theorem rig_sum {T Q q G χ R t E s : ℝ} (hT : 1 ≤ T) (hQ : 0 ≤ Q) (hqG : 0 ≤ q ∧ 0 ≤ G ∧ 0 ≤ t ∧ 0 ≤ E)
    (hχ : 0 ≤ χ) (hR : 0 ≤ R) (hs : 0 ≤ s) (h1 : R ≤ t * E) :
    T * (4 * Q * (χ + R)) * s + T * ((χ + (q + 1) * R) * s) + G * R * s ≤
      T * ((4 * Q + (2 + q) + G) * (1 + t)) * ((χ + E) * s) := by
  obtain ⟨hq, hG, ht, hE⟩ := hqG
  have g1 : G * R ≤ T * (G * R) := le_mul_of_one_le_left (mul_nonneg hG hR) hT
  have g2 : (χ + (q + 1) * R) + G * R ≤ ((2 + q) + G) * (χ + R) := by
    nlinarith [mul_nonneg hq hχ, mul_nonneg hG hχ]
  have f2 : χ + R ≤ (1 + t) * (χ + E) := by nlinarith [mul_nonneg ht hχ]
  calc _ ≤ (T * (4 * Q * (χ + R)) + T * (χ + (q + 1) * R) + T * (G * R)) * s := by
        linear_combination mul_le_mul_of_nonneg_right g1 hs
    _ = T * (4 * Q * (χ + R) + ((χ + (q + 1) * R) + G * R)) * s := by ring
    _ ≤ T * (4 * Q * (χ + R) + ((2 + q) + G) * (χ + R)) * s := by gcongr
    _ = T * ((4 * Q + (2 + q) + G) * (χ + R)) * s := by ring
    _ ≤ T * ((4 * Q + (2 + q) + G) * ((1 + t) * (χ + E))) * s := by gcongr
    _ = _ := by ring

section Model
variable {p n : ℕ} {B : Matrix (Fin p) (Fin p) ℝ} {A : Matrix (Fin n) (Fin n) ℝ} {τ₀ τ : ℝ}
  {atoms : Finset ℝ} {ι : Type*} {l u : ι → ℝ}

theorem rig_detBounds (H : RegularModel B A τ₀ τ atoms l u) (hn : 2 ≤ n) {τA : ℝ} (hτA : 0 < τA)
    {z : ℂ} (hre : |z.re| ≤ τ⁻¹) (hat : ∀ γ ∈ atoms, τA ≤ |z.re - γ|) (hz : 0 < z.im)
    (hz1 : z.im ≤ τ⁻¹) (hE : z.re ∉ (detLaw B A).support) :
    DetBounds B A z (mdet B A z) (rigK τ₀ τ (tauP τ₀ τ τA)) := by
  have : Nonempty (Fin p) := ⟨⟨0, H.pos.1⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, H.pos.2⟩⟩
  have hC := (outside_bounds H hn hτA hre hat hz hz1 hE).2
  have a1 := norm_nonneg (Mof B z (phi A (mdet B A z)))
  have a2 := norm_nonneg (Rof A (mdet B A z))
  have a3 : 0 < τ₀⁻¹ := inv_pos.mpr H.tau0_pos
  have a4 : 0 < τ⁻¹ := inv_pos.mpr H.tau_pos
  have hn0 : (0 : ℝ) < n := by exact_mod_cast H.pos.2
  have hK : τ₀⁻¹ ≤ rigK τ₀ τ (tauP τ₀ τ τA) := by unfold rigK; linarith
  refine ⟨by unfold rigK; linarith, H.symm_B, H.symm_A, hz, mdet_spec H.symm_B H.symm_A hz, ?_, ?_,
    H.norm_A.trans hK, H.norm_B.trans hK, ?_, by unfold rigK; linarith, by unfold rigK; linarith⟩
  · rw [Fintype.card_fin, Fintype.card_fin]
    exact H.p_le.trans (mul_le_mul_of_nonneg_right hK hn0.le)
  · rw [Fintype.card_fin, Fintype.card_fin]
    have h1 : τ₀ * n ≤ p := (le_div_iff₀ hn0).mp H.aspect_low
    have h2 : (n : ℝ) ≤ τ₀⁻¹ * p := by
      rw [← div_eq_inv_mul, le_div_iff₀ H.tau0_pos]; linarith
    exact h2.trans (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg _))
  · have h1 := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_pos hz] at h1
    unfold rigK; linarith

/-- Above height `√(√κ̂/n)`, the control scale Ψ is bounded by a constant times
`√(Im m/(nη))`, under the stated spectral separation and size bounds. -/
theorem rig_high (H : RegularModel B A τ₀ τ atoms l u) (hn : 2 ≤ n) {τA : ℝ} (hτA : 0 < τA)
    {z : ℂ} (hre : |z.re| ≤ τ⁻¹) (hat : ∀ γ ∈ atoms, τA ≤ |z.re - γ|) (hz : 0 < z.im)
    (hz1 : z.im ≤ τ⁻¹) (hE : z.re ∉ (detLaw B A).support) {k : ℝ}
    (hk : k = kapHat (detLaw B A) (tauP τ₀ τ τA) z.re) (hk0 : 0 < k)
    (hN : 1 ≤ n * √k ^ 3) (hη : √(√k / n) ≤ z.im) :
    psiPt B A z ≤ (1 + √(2 / olocLo τ₀ τ (tauP τ₀ τ τA))) * rigErr B A z := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast H.pos.2
  have h' := tauP_pos H.tau0_pos H.tau_pos hτA
  have hk1 : k ≤ 1 := hk.trans_le
    ((min_le_right _ _).trans (tauP_le_one H.tau0_pos H.tau_pos H.tau_le))
  have hc := olocLo_pos H.tau0_pos H.tau_pos h'
  have hR := rigNum_mk hn0 (Real.sqrt_pos.mpr hk0) (Real.sqrt_le_one.mpr hk1) hN
  have hb := (outside_bounds H hn hτA hre hat hz hz1 hE).1.1
  rw [← hk] at hb
  have h1 := hR.step2 (c := olocLo τ₀ τ (tauP τ₀ τ τA)) (x := (mdet B A z).im / z.im) hc hη (by
    rw [Real.sq_sqrt hk0.le, le_div_iff₀ hz]
    calc _ = olocLo τ₀ τ (tauP τ₀ τ τA) * (z.im / √(k + z.im)) := by ring
      _ ≤ _ := hb)
  rw [psiPt, add_mul, one_mul]
  exact add_le_add le_rfl h1

/-- `J - Π` at the point `z`. -/
noncomputable def JmPi (B : Matrix (Fin p) (Fin p) ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (z : ℂ)
    (Z : Matrix (Fin n) (Fin p) ℝ) : Matrix (Idx (Fin p) (Fin n)) (Idx (Fin p) (Fin n)) ℂ :=
  Jmat B A z Z - Pimat B A z (mdet B A z)

/-- At height κ̂/2, a diagonal resolvent error bound controls Im J on a real vector
by a constant times `T (χ + √κ̂)` times its squared norm. -/
theorem rig_imJ (H : RegularModel B A τ₀ τ atoms l u) (hn : 2 ≤ n) {τA : ℝ} (hτA : 0 < τA)
    {w : ℂ} (hre : |w.re| ≤ τ⁻¹) (hat : ∀ γ ∈ atoms, τA ≤ |w.re - γ|)
    (hE : w.re ∉ (detLaw B A).support) {k : ℝ}
    (hk : k = kapHat (detLaw B A) (tauP τ₀ τ τA) w.re) (hk0 : 0 < k)
    (hN : 1 ≤ n * √k ^ 3) (hw : w.im = k / 2) (Z : Matrix (Fin n) (Fin p) ℝ) {T χ : ℝ}
    (hT : 1 ≤ T) (hχ : 0 ≤ χ) (x : Idx (Fin p) (Fin n) → ℝ)
    (hx : ‖rv x ⬝ᵥ (JmPi B A w Z *ᵥ rv x)‖ ≤
      T * ((χ + psiPt B A w) * (√(∑ a, x a ^ 2) * √(∑ a, x a ^ 2)))) :
    (rv x ⬝ᵥ (Jmat B A w Z *ᵥ rv x)).im ≤
      T * rigQ τ₀ τ (tauP τ₀ τ τA) * (χ + √k) * √(∑ a, x a ^ 2) ^ 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, H.pos.2⟩⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast H.pos.2
  have h' := tauP_pos H.tau0_pos H.tau_pos hτA
  have hk1 : k ≤ 1 := hk.trans_le
    ((min_le_right _ _).trans (tauP_le_one H.tau0_pos H.tau_pos H.tau_le))
  have hτ1 : 1 ≤ τ⁻¹ := (one_le_inv₀ H.tau_pos).mpr H.tau_le
  have hw0 : 0 < w.im := by rw [hw]; positivity
  have hw1 : w.im ≤ τ⁻¹ := by rw [hw]; linarith
  have hR := rigNum_mk hn0 (Real.sqrt_pos.mpr hk0) (Real.sqrt_le_one.mpr hk1) hN
  have hb := (outside_bounds H hn hτA hre hat hw0 hw1 hE).1.2
  rw [← hk] at hb
  have D := rig_detBounds H hn hτA hre hat hw0 hw1 hE
  have hPi := D.im_Pi
  have hK := D.one_le
  have hC := olocUp_pos H.tau0_pos H.tau_pos h'
  unfold rigQ
  set K := rigK τ₀ τ (tauP τ₀ τ τA)
  set C := olocUp τ₀ τ (tauP τ₀ τ τA)
  set r := √k with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr hk0
  have hrk : r ^ 2 = k := Real.sq_sqrt hk0.le
  set R := √(1 / ((n : ℝ) * r))
  -- `Im m(w)`
  have m1 : (mdet B A w).im / w.im ≤ C / r := by
    refine le_trans (div_le_div_of_nonneg_right hb hw0.le) ?_
    rw [← hrk]
    exact div_sqrt_div_le hC.le hr0 hw0
  have m2 : (mdet B A w).im ≤ C * r := by
    have h1 := (div_le_iff₀ hw0).mp m1
    refine h1.trans ?_
    rw [hw, ← hrk]
    have e : C / r * (r ^ 2 / 2) = C * r / 2 := by field_simp
    rw [e]
    have : 0 < C * r := mul_pos hC hr0
    linarith
  -- `Ψ(w)`
  have p1 : rigErr B A w ≤ √C * r :=
    (hR.sqrt_le hC.le m1).trans (mul_le_mul_of_nonneg_left hR.R_le (Real.sqrt_nonneg _))
  have p2 : ((n : ℝ) * w.im)⁻¹ ≤ 2 * r := by
    rw [inv_le_iff_one_le_mul₀ (by positivity), hw, ← hrk]
    calc (1 : ℝ) ≤ n * r ^ 3 := hN
      _ = _ := by ring
  have p3 : psiPt B A w ≤ (√C + 2) * r := by unfold psiPt; linarith
  set s := √(∑ a, x a ^ 2)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have e1 : rv x ⬝ᵥ (Jmat B A w Z *ᵥ rv x) = rv x ⬝ᵥ (JmPi B A w Z *ᵥ rv x) +
      rv x ⬝ᵥ (Pimat B A w (mdet B A w) *ᵥ rv x) := by
    rw [← dotProduct_add, ← Matrix.add_mulVec, JmPi, sub_add_cancel]
  rw [e1, Complex.add_im]
  have h1 : (rv x ⬝ᵥ (JmPi B A w Z *ᵥ rv x)).im ≤ T * ((χ + (√C + 2) * r) * (s * s)) :=
    ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans (hx.trans (by gcongr))
  have h2 : (rv x ⬝ᵥ (Pimat B A w (mdet B A w) *ᵥ rv x)).im ≤
      T * (40 * K ^ 11 * (C * r) * (s * s)) := by
    refine (im_form_le _ x).trans ?_
    have h3 : 0 ≤ 40 * K ^ 11 * (C * r) * (s * s) := by positivity
    refine le_trans ?_ (le_mul_of_one_le_left h3 hT)
    refine mul_le_mul_of_nonneg_right (hPi.trans ?_) (by positivity)
    gcongr
  refine (add_le_add h1 h2).trans ?_
  have h4 : (χ + (√C + 2) * r) + 40 * K ^ 11 * (C * r) ≤
      (3 + √C + 40 * K ^ 11 * C) * (χ + r) := by
    have q1 : 0 ≤ √C := Real.sqrt_nonneg _
    have q2 : 0 ≤ 40 * K ^ 11 * C := by positivity
    nlinarith [mul_nonneg q1 hχ, mul_nonneg q2 hχ]
  calc _ = T * ((χ + (√C + 2) * r) + 40 * K ^ 11 * (C * r)) * s ^ 2 := by ring
    _ ≤ T * ((3 + √C + 40 * K ^ 11 * C) * (χ + r)) * s ^ 2 := by gcongr
    _ = _ := by ring

/-- Below height `√(√κ̂/n)`, error bounds at that height and at κ̂/2, together with
empirical spectral separation by κ̂/2, bound the bilinear error by
`T * rigS * (χ + rigErr)` times the vector norms. -/
theorem rig_low (H : RegularModel B A τ₀ τ atoms l u) (hn : 2 ≤ n) {τA : ℝ} (hτA : 0 < τA)
    {z z₀ w : ℂ} (hre : |z.re| ≤ τ⁻¹) (hat : ∀ γ ∈ atoms, τA ≤ |z.re - γ|) (hz : 0 < z.im)
    (hE : z.re ∉ (detLaw B A).support) {k : ℝ}
    (hk : k = kapHat (detLaw B A) (tauP τ₀ τ τA) z.re) (hk0 : 0 < k)
    (hN : 1 ≤ n * √k ^ 3) (hη : z.im ≤ √(√k / n))
    (hz₀ : z₀ = ⟨z.re, √(√k / n)⟩) (hw : w = ⟨z.re, k / 2⟩) (Z : Matrix (Fin n) (Fin p) ℝ)
    (hgap : ∀ x ∈ spectrum ℝ (Zᵀ * A * Z + B), k / 2 ≤ |x - z.re|) {T χ : ℝ}
    (hT : 1 ≤ T) (hχ : 0 ≤ χ) (x y : Idx (Fin p) (Fin n) → ℝ)
    (h0 : ‖rv x ⬝ᵥ (JmPi B A z₀ Z *ᵥ rv y)‖ ≤
      T * ((χ + psiPt B A z₀) * (√(∑ a, x a ^ 2) * √(∑ a, y a ^ 2))))
    (hx : ‖rv x ⬝ᵥ (JmPi B A w Z *ᵥ rv x)‖ ≤
      T * ((χ + psiPt B A w) * (√(∑ a, x a ^ 2) * √(∑ a, x a ^ 2))))
    (hy : ‖rv y ⬝ᵥ (JmPi B A w Z *ᵥ rv y)‖ ≤
      T * ((χ + psiPt B A w) * (√(∑ a, y a ^ 2) * √(∑ a, y a ^ 2)))) :
    ‖rv x ⬝ᵥ (JmPi B A z Z *ᵥ rv y)‖ ≤ T * rigS τ₀ τ (tauP τ₀ τ τA) *
      ((χ + rigErr B A z) * (√(∑ a, x a ^ 2) * √(∑ a, y a ^ 2))) := by
  have : Nonempty (Fin p) := ⟨⟨0, H.pos.1⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, H.pos.2⟩⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast H.pos.2
  have h' := tauP_pos H.tau0_pos H.tau_pos hτA
  have hk1 : k ≤ 1 := hk.trans_le
    ((min_le_right _ _).trans (tauP_le_one H.tau0_pos H.tau_pos H.tau_le))
  have hκ : k ≤ Metric.infDist z.re (detLaw B A).support := hk.trans_le (min_le_left _ _)
  have hτ1 : 1 ≤ τ⁻¹ := (one_le_inv₀ H.tau_pos).mpr H.tau_le
  have hR := rigNum_mk hn0 (Real.sqrt_pos.mpr hk0) (Real.sqrt_le_one.mpr hk1) hN
  have hc := olocLo_pos H.tau0_pos H.tau_pos h'
  have hC := olocUp_pos H.tau0_pos H.tau_pos h'
  have jx := rig_imJ H hn hτA (w := w) (by rw [hw]; exact hre) (by rw [hw]; exact hat)
    (by rw [hw]; exact hE) (by rw [hw]; exact hk) hk0 hN (by rw [hw]) Z hT hχ x hx
  have jy := rig_imJ H hn hτA (w := w) (by rw [hw]; exact hre) (by rw [hw]; exact hat)
    (by rw [hw]; exact hE) (by rw [hw]; exact hk) hk0 hN (by rw [hw]) Z hT hχ y hy
  have hQ : 0 ≤ rigQ τ₀ τ (tauP τ₀ τ τA) := by
    have D := rig_detBounds H hn hτA (z := ⟨z.re, k⟩) hre hat hk0 (hk1.trans hτ1) hE
    have := D.one_le
    unfold rigQ; positivity
  -- the bounds of `Im m` at all heights
  have hbd : ∀ s : ℝ, 0 < s → s ≤ 1 →
      (olocLo τ₀ τ (tauP τ₀ τ τA) * (s / √(k + s)) ≤ (mdet B A ⟨z.re, s⟩).im ∧
        (mdet B A ⟨z.re, s⟩).im ≤ olocUp τ₀ τ (tauP τ₀ τ τA) * (s / √(k + s))) ∧
      ‖Mof B ⟨z.re, s⟩ (phi A (mdet B A ⟨z.re, s⟩))‖ + ‖Rof A (mdet B A ⟨z.re, s⟩)‖ ≤
        olocCM τ₀ τ (tauP τ₀ τ τA) := fun s hs hs1 => by
    have h := outside_bounds H hn hτA (z := ⟨z.re, s⟩) hre hat hs (hs1.trans hτ1) hE
    rw [← hk] at h
    exact h
  unfold rigS
  set Q := rigQ τ₀ τ (tauP τ₀ τ τA)
  set C := olocUp τ₀ τ (tauP τ₀ τ τA)
  set c := olocLo τ₀ τ (tauP τ₀ τ τA)
  set cM := olocCM τ₀ τ (tauP τ₀ τ τA)
  set r := √k with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr hk0
  have hrk : r ^ 2 = k := Real.sq_sqrt hk0.le
  set h := √(r / (n : ℝ)) with hh
  set R := √(1 / ((n : ℝ) * r)) with hRd
  have hR0 := hR.R_pos
  have hh0 : 0 < h := hR.h_pos
  have hhk : h ≤ k := hrk ▸ hR.h_le
  have hz₀i : 0 < z₀.im := by rw [hz₀]; exact hh0
  have ezz : (⟨z.re, z.im⟩ : ℂ) = z := rfl
  set sx := √(∑ a, x a ^ 2)
  set sy := √(∑ a, y a ^ 2)
  have hsx : 0 ≤ sx := Real.sqrt_nonneg _
  have hsy : 0 ≤ sy := Real.sqrt_nonneg _
  -- Spectral increments
  have s1 : R ≤ √(2 / c) * rigErr B A z := by
    refine hR.step1 hc ?_
    have h1 := (hbd h hh0 (hhk.trans hk1)).1.1
    have h2 := im_mdet_div_le H.symm_B H.symm_A (z := z) (z' := ⟨z.re, h⟩) rfl hz hη
    refine le_trans ?_ h2
    rw [hrk, le_div_iff₀ hh0]
    calc _ = c * (h / √(k + h)) := by ring
      _ ≤ _ := h1
  -- Error at the transition height
  have t2 : psiPt B A z₀ ≤ (√C + 1) * R := by
    have h1 : (mdet B A z₀).im / z₀.im ≤ C / r := by
      rw [hz₀]
      refine le_trans (div_le_div_of_nonneg_right (hbd h hh0 (hhk.trans hk1)).1.2 hh0.le) ?_
      rw [← hrk]; exact div_sqrt_div_le hC.le hr0 hh0
    have h2 := hR.sqrt_le hC.le h1
    have h3 : ((n : ℝ) * z₀.im)⁻¹ = R := by rw [hz₀]; exact hR.inv_h
    rw [psiPt, h3, add_mul, one_mul]
    exact add_le_add h2 le_rfl
  -- Random resolvent increment
  have t1 : ‖rv x ⬝ᵥ ((Jmat B A z Z - Jmat B A z₀ Z) *ᵥ rv y)‖ ≤
      T * (4 * Q * (χ + R)) * (sx * sy) := by
    have h1 := J_vert_form_le H.symm_B H.symm_A Z hk0 hz hz₀i (w := w) (by rw [hz₀])
      (by rw [hw]) (by rw [hw]) hgap x y
    have hzz : ‖z - z₀‖ ≤ h := by
      have h2 := Complex.norm_le_abs_re_add_abs_im (z - z₀)
      rw [hz₀] at h2 ⊢
      simp only [Complex.sub_re, Complex.sub_im, sub_self, abs_zero, zero_add] at h2
      refine h2.trans ?_
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    refine h1.trans ?_
    rw [← hrk]
    exact hR.first (zero_le_one.trans hT) hQ hχ hzz hsx hsy jx jy
  -- Deterministic resolvent increment
  have hP0 := piDerC_nonneg τ₀ cM
  have t3 : ‖rv x ⬝ᵥ ((Pimat B A z₀ (mdet B A z₀) - Pimat B A z (mdet B A z)) *ᵥ rv y)‖ ≤
      piDerC τ₀ cM * (1 + 2 * C) * R * (sx * sy) := by
    refine (norm_rv_form_le _ x y).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have h1 := norm_Pi_vert_le (τ₀ := τ₀) (b := cM) (q := 2 * C / r) H.symm_B H.symm_A H.norm_A
      (by simpa using H.aspect_up) (E := z.re) hz hη
      (fun s hs => (hbd s (hz.trans_le hs.1) (hs.2.trans (hhk.trans hk1))).2)
      (fun s hs => by
        have h2 := im_mdet_div_le_gap H (z := ⟨z.re, s⟩) (w := ⟨z.re, k⟩) (hz.trans_le hs.1) hk0
          rfl hκ
        refine h2.trans ?_
        rw [mul_div_assoc]
        refine mul_le_mul_of_nonneg_left ?_ zero_le_two
        refine le_trans (div_le_div_of_nonneg_right (hbd k hk0 hk1).1.2 hk0.le) ?_
        have := div_sqrt_div_le hC.le hr0 hk0
        rwa [hrk] at this)
    rw [ezz, ← hz₀] at h1
    refine h1.trans ?_
    have h5 : (1 + 2 * C / r) * (h - z.im) ≤ (1 + 2 * C) * R := by
      calc _ ≤ (1 + 2 * C / r) * h := by gcongr; linarith
        _ = (r + 2 * C) * R := by rw [hR.h_eq]; field_simp
        _ ≤ _ := by gcongr; exact hR.r_le
    calc _ = piDerC τ₀ cM * ((1 + 2 * C / r) * (h - z.im)) := by ring
      _ ≤ piDerC τ₀ cM * ((1 + 2 * C) * R) := by gcongr
      _ = _ := by ring
  have e : JmPi B A z Z = (Jmat B A z Z - Jmat B A z₀ Z) + JmPi B A z₀ Z +
      (Pimat B A z₀ (mdet B A z₀) - Pimat B A z (mdet B A z)) := by
    unfold JmPi; abel
  rw [e, Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add]
  have t2' := h0.trans (show _ ≤ T * ((χ + (√C + 1) * R) * (sx * sy)) by gcongr)
  refine (norm_add₃_le).trans ((add_le_add (add_le_add t1 t2') t3).trans ?_)
  exact rig_sum hT hQ ⟨Real.sqrt_nonneg _, by positivity, Real.sqrt_nonneg _, Real.sqrt_nonneg _⟩ hχ
    hR0.le (mul_nonneg hsx hsy) s1

end Model

end AnisotropicLocalLaws
