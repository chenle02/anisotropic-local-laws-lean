import AnisotropicLocalLaws.Probability.StochasticDomination
import AnisotropicLocalLaws.Resolvent.Ward

/-! # Stochastic Ward and resolvent product bounds

`Standing` collects initial control of the resolvent and deterministic comparison matrix.
`Standing.ward_type` bounds weighted resolvent energies.
`Standing.product_two` and `Standing.product_three` control products with bounded weights.
-/


open MeasureTheory Filter
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

/-! ### Stochastic domination rules -/

section Rules
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {U V : ℕ → Type*} {ξ ζ θ : ∀ n, U n → Ω n → ℝ}

/-- Change of index. -/
theorem SDom.comap (h : SDom μ ξ ζ) (f : ∀ n, V n → U n) :
    SDom μ (fun n v => ξ n (f n v)) (fun n v => ζ n (f n v)) := by
  intro ε hε D hD
  filter_upwards [h ε hε D hD] with n hn v
  exact hn (f n v)

variable [∀ n, IsProbabilityMeasure (μ n)]

omit [∀ n, IsProbabilityMeasure (μ n)] in
theorem SDom.refl (hζ : ∀ n u ω, 0 ≤ ζ n u ω) : SDom μ ζ ζ := SDom.of_le hζ fun _ _ _ => le_rfl

/-- Multiplication by a deterministic nonnegative factor. -/
theorem SDom.det_mul (c : ∀ n, U n → ℝ) (hc : ∀ n u, 0 ≤ c n u) (h : SDom μ ξ ζ) :
    SDom μ (fun n u ω => c n u * ξ n u ω) (fun n u ω => c n u * ζ n u ω) := by
  intro ε hε D hD
  filter_upwards [h ε hε D hD] with n hn u
  refine (measureReal_mono fun ω hω => ?_).trans (hn u)
  have hω' : (n : ℝ) ^ ε * (c n u * ζ n u ω) < c n u * ξ n u ω := hω
  change (n : ℝ) ^ ε * ζ n u ω < ξ n u ω
  by_contra hcon
  have := mul_le_mul_of_nonneg_left (not_lt.mp hcon) (hc n u)
  nlinarith

theorem SDom.pow (hξ : ∀ n u ω, 0 ≤ ξ n u ω) (hζ : ∀ n u ω, 0 ≤ ζ n u ω) (h : SDom μ ξ ζ)
    (r : ℕ) : SDom μ (fun n u ω => ξ n u ω ^ r) (fun n u ω => ζ n u ω ^ r) := by
  induction r with
  | zero => exact SDom.of_le (fun _ _ _ => by simp) (fun _ _ _ => by simp)
  | succ r ih =>
    simp only [pow_succ]
    exact SDom.mul hξ (fun n u ω => pow_nonneg (hζ n u ω) r) ih h

/-- A bound that holds on an event of high probability, followed by a domination. -/
theorem SDom.whp_trans {Ξ : ∀ n, Set (Ω n)} (hΞ : WHP μ Ξ) (hζ : ∀ n u ω, 0 ≤ ζ n u ω)
    (hle : ∀ n u, ∀ ω ∈ Ξ n, ξ n u ω ≤ ζ n u ω) (h : SDom μ ζ θ) : SDom μ ξ θ :=
  (SDom.of_whp hΞ hζ hle).trans h

/-- A fixed finite sum of families with a common bound. -/
theorem SDom.fin_sum {κ : Type*} [Fintype κ] {ξ : ∀ n, U n → κ → Ω n → ℝ}
    (hζ : ∀ n u ω, 0 ≤ ζ n u ω)
    (h : SDom μ (U := fun n => U n × κ) (fun n u => ξ n u.1 u.2) (fun n u => ζ n u.1)) :
    SDom μ (fun n u ω => ∑ k, ξ n u k ω) ζ := by
  have h1 := SDom.sum (μ := μ) (V := fun _ => κ) (ξ := ξ) (ζ := fun n u _ => ζ n u) 1
    (by
      filter_upwards [eventually_ge_atTop (Fintype.card κ)] with n hn
      rw [Real.rpow_one]; exact_mod_cast hn) h
  refine SDom.of_const_mul (Fintype.card κ) hζ (h1.mono_right fun n u ω => ?_)
  simp

end Rules

/-! ### Vector and matrix norm balls -/

/-- The labels at size `n`. -/
abbrev Ix (p : ℕ → ℕ) (n : ℕ) := Idx (Fin (p n)) (Fin n)

/-- Deterministic complex vectors of Euclidean norm at most `1`. -/
abbrev Ball (p : ℕ → ℕ) (n : ℕ) := {x : Ix p n → ℂ // vectorEnergy x ≤ 1}

/-- Deterministic matrices of operator norm at most `1`. -/
abbrev MBall (p : ℕ → ℕ) (n : ℕ) := {F : Matrix (Ix p n) (Ix p n) ℂ // ‖F‖ ≤ 1}

/-- Symmetric data with bounded norm and aspect ratio, deterministic comparison
norm and imaginary-part bounds, and an initial anisotropic error profile.
The field `norm_Z` requires a high-probability bound on the norm of `Z`. -/
structure Standing {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    {U : ℕ → Type*} (p : ℕ → ℕ) (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (A : ∀ n, Matrix (Fin n) (Fin n) ℝ) (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ)
    (z : ∀ n, U n → ℂ) (PiD : ∀ n, U n → Matrix (Ix p n) (Ix p n) ℂ)
    (im_m φ : ∀ n, U n → ℝ) (K : ℝ) : Prop where
  one_le : 1 ≤ K
  symm_B : ∀ n, (B n)ᵀ = B n
  symm_A : ∀ n, (A n)ᵀ = A n
  im_z : ∀ n u, 0 < (z n u).im
  aspect : ∀ n, (p n : ℝ) ≤ K * n
  norm_A : ∀ n, ‖(A n).map Complex.ofReal‖ ≤ K
  phi_nonneg : ∀ n u, 0 ≤ φ n u
  im_lower : ∀ n u, (z n u).im ≤ K * im_m n u
  norm_Pi : ∀ n u, ‖PiD n u‖ ≤ K
  im_Pi : ∀ n u, ‖matrixImaginaryPart (PiD n u)‖ ≤ K * im_m n u
  norm_Z : WHP μ fun n => {ω | ‖(Z n ω).map Complex.ofReal‖ ≤ K}
  close : ODomMat μ (fun n u ω => Jmat (B n) (A n) (z n u) (Z n ω) - PiD n u)
    (fun n u _ => φ n u)

/-- The ratio `(im_m + φ)/Im z`, used as the resolvent energy scale. -/
noncomputable def nrho {U : ℕ → Type*} (z : ∀ n, U n → ℂ) (im_m φ : ∀ n, U n → ℝ)
    (n : ℕ) (u : U n) : ℝ := (im_m n u + φ n u) / (z n u).im

section StandingBounds

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {U : ℕ → Type*} {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {z : ∀ n, U n → ℂ} {PiD : ∀ n, U n → Matrix (Ix p n) (Ix p n) ℂ}
  {im_m φ : ∀ n, U n → ℝ} {K : ℝ}

theorem Standing.im_m_pos (H : Standing μ p B A Z z PiD im_m φ K) (n : ℕ) (u : U n) : 0 < im_m n u := by
  have h1 := H.im_z n u
  have h2 := H.im_lower n u
  have h3 := H.one_le
  by_contra h
  nlinarith [not_lt.mp h]

theorem Standing.nrho_pos (H : Standing μ p B A Z z PiD im_m φ K) (n : ℕ) (u : U n) :
    0 < nrho z im_m φ n u :=
  div_pos (by linarith [H.im_m_pos n u, H.phi_nonneg n u]) (H.im_z n u)

/-- Real and imaginary parts of a vector. -/
theorem Standing.re_im_decomp {ι : Type*} (x : ι → ℂ) :
    x = rv (fun a => (x a).re) + Complex.I • rv (fun a => (x a).im) := by
  ext a
  simp [rv, mul_comm Complex.I]

theorem Standing.energy_re {ι : Type*} [Fintype ι] (x : ι → ℂ) :
    ∑ a, (x a).re ^ 2 ≤ vectorEnergy x :=
  Finset.sum_le_sum fun a _ => by
    have := Complex.abs_re_le_norm (x a)
    rw [← sq_abs]; gcongr

theorem Standing.energy_im {ι : Type*} [Fintype ι] (x : ι → ℂ) :
    ∑ a, (x a).im ^ 2 ≤ vectorEnergy x :=
  Finset.sum_le_sum fun a _ => by
    have := Complex.abs_im_le_norm (x a)
    rw [← sq_abs]; gcongr

theorem Standing.energy_rv {ι : Type*} [Fintype ι] (u : ι → ℝ) : vectorEnergy (rv u) = ∑ a, u a ^ 2 := by
  simp [vectorEnergy, rv]

/-- `J - Π` between real vectors of norm at most one. -/
theorem Standing.close_real (H : Standing μ p B A Z z PiD im_m φ K) [∀ n, IsProbabilityMeasure (μ n)] :
    SDom μ (U := fun n => U n × {v : Ix p n → ℝ // ∑ a, v a ^ 2 ≤ 1} ×
        {v : Ix p n → ℝ // ∑ a, v a ^ 2 ≤ 1})
      (fun n u ω => ‖rv u.2.1.1 ⬝ᵥ ((Jmat (B n) (A n) (z n u.1) (Z n ω) - PiD n u.1) *ᵥ
        rv u.2.2.1)‖) (fun n u _ => φ n u.1) := by
  have h := H.close.comap (V := fun n => U n × {v : Ix p n → ℝ // ∑ a, v a ^ 2 ≤ 1} ×
    {v : Ix p n → ℝ // ∑ a, v a ^ 2 ≤ 1}) (fun n u => (u.1, u.2.1.1, u.2.2.1))
  refine h.mono_right fun n u ω => ?_
  refine mul_le_of_le_one_right (H.phi_nonneg n u.1) ?_
  have h1 : √(∑ a, u.2.1.1 a ^ 2) ≤ 1 := Real.sqrt_le_one.mpr u.2.1.2
  have h2 : √(∑ a, u.2.2.1 a ^ 2) ≤ 1 := Real.sqrt_le_one.mpr u.2.2.2
  exact (mul_le_mul h1 h2 (Real.sqrt_nonneg _) zero_le_one).trans (one_mul 1).le

variable [∀ n, IsProbabilityMeasure (μ n)]

/-- Real parts and imaginary parts of the ball. -/
def Standing.rePart {n : ℕ} (x : Ball p n) : {v : Ix p n → ℝ // ∑ a, v a ^ 2 ≤ 1} :=
  ⟨fun a => (x.1 a).re, (energy_re x.1).trans x.2⟩

def Standing.imPart {n : ℕ} (x : Ball p n) : {v : Ix p n → ℝ // ∑ a, v a ^ 2 ≤ 1} :=
  ⟨fun a => (x.1 a).im, (energy_im x.1).trans x.2⟩

/-- `J - Π` between complex vectors of norm at most one. -/
theorem Standing.close_complex (H : Standing μ p B A Z z PiD im_m φ K) :
    SDom μ (U := fun n => U n × Ball p n × Ball p n)
      (fun n u ω => ‖u.2.1.1 ⬝ᵥ ((Jmat (B n) (A n) (z n u.1) (Z n ω) - PiD n u.1) *ᵥ u.2.2.1)‖)
      (fun n u _ => φ n u.1) := by
  have h := H.close_real
  have h1 := h.comap (V := fun n => U n × Ball p n × Ball p n)
    (fun n u => (u.1, rePart u.2.1, rePart u.2.2))
  have h2 := h.comap (V := fun n => U n × Ball p n × Ball p n)
    (fun n u => (u.1, rePart u.2.1, imPart u.2.2))
  have h3 := h.comap (V := fun n => U n × Ball p n × Ball p n)
    (fun n u => (u.1, imPart u.2.1, rePart u.2.2))
  have h4 := h.comap (V := fun n => U n × Ball p n × Ball p n)
    (fun n u => (u.1, imPart u.2.1, imPart u.2.2))
  refine SDom.of_const_mul 4 (fun n u _ => H.phi_nonneg n u.1)
    ((((h1.add h2).add (h3.add h4)).mono_left fun n u ω => ?_).mono_right fun n u ω => ?_)
  · generalize Jmat (B n) (A n) (z n u.1) (Z n ω) - PiD n u.1 = M
    have e : u.2.1.1 ⬝ᵥ (M *ᵥ u.2.2.1) =
        (rv (rePart u.2.1).1 ⬝ᵥ (M *ᵥ rv (rePart u.2.2).1) +
          Complex.I * (rv (rePart u.2.1).1 ⬝ᵥ (M *ᵥ rv (imPart u.2.2).1))) +
        (Complex.I * (rv (imPart u.2.1).1 ⬝ᵥ (M *ᵥ rv (rePart u.2.2).1)) +
          Complex.I * (Complex.I * (rv (imPart u.2.1).1 ⬝ᵥ (M *ᵥ rv (imPart u.2.2).1)))) := by
      conv_lhs => rw [re_im_decomp u.2.1.1, re_im_decomp u.2.2.1]
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, rePart, imPart]
      ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_)
      ((norm_add_le _ _).trans ?_)) <;> simp
  · simp only
    linarith

/-- Bilinear resolvent entries on the Euclidean unit ball are dominated by `1 + φ`. -/
theorem Standing.entry_bound (H : Standing μ p B A Z z PiD im_m φ K) :
    SDom μ (U := fun n => U n × Ball p n × Ball p n)
      (fun n u ω => ‖u.2.1.1 ⬝ᵥ (Jmat (B n) (A n) (z n u.1) (Z n ω) *ᵥ u.2.2.1)‖)
      (fun n u _ => 1 + φ n u.1) := by
  have hK := H.one_le
  have hc : SDom μ (U := fun n => U n × Ball p n × Ball p n) (fun _ _ _ => K ^ 2)
      (fun _ _ _ => 1) :=
    SDom.of_const_mul (K ^ 2) (fun _ _ _ => zero_le_one)
      (SDom.of_le (fun _ _ _ => by positivity) fun _ _ _ => by simp)
  refine (hc.add H.close_complex).mono_left fun n u ω => ?_
  have e : u.2.1.1 ⬝ᵥ (Jmat (B n) (A n) (z n u.1) (Z n ω) *ᵥ u.2.2.1) =
      u.2.1.1 ⬝ᵥ (PiD n u.1 *ᵥ u.2.2.1) + u.2.1.1 ⬝ᵥ
        ((Jmat (B n) (A n) (z n u.1) (Z n ω) - PiD n u.1) *ᵥ u.2.2.1) := by
    rw [← dotProduct_add, ← Matrix.add_mulVec, add_sub_cancel]
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  have h1 := norm_dotProduct_le_energy u.2.1.1 (PiD n u.1 *ᵥ u.2.2.1)
  have h2 := vectorEnergy_mulVec_le (PiD n u.1) u.2.2.1 K (by linarith) (H.norm_Pi n u.1)
  have h3 := u.2.1.2
  have h4 := u.2.2.2
  have h5 := mul_le_mul_of_nonneg_left h4 (sq_nonneg K)
  nlinarith

/-- The deterministic constant of the full energy bound. -/
def Standing.cE (K : ℝ) : ℝ := 3 + 3 * K ^ 2 + 3 * K ^ 4

/-- **Ward-type bound**, core form: `‖J x‖² ≺ n ϱ²`, uniformly in complex `‖x‖ ≤ 1`. -/
theorem Standing.ward_type_core (H : Standing μ p B A Z z PiD im_m φ K) :
    SDom μ (U := fun n => U n × Ball p n)
      (fun n u ω => vectorEnergy (Jmat (B n) (A n) (z n u.1) (Z n ω) *ᵥ u.2.1))
      (fun n u _ => nrho z im_m φ n u.1) := by
  have hK := H.one_le
  have hcE : 0 < cE K := by unfold cE; positivity
  have d1 := H.close_real.comap (V := fun n => U n × Ball p n)
    (fun n u => (u.1, rePart u.2, rePart u.2))
  have d2 := H.close_real.comap (V := fun n => U n × Ball p n)
    (fun n u => (u.1, imPart u.2, imPart u.2))
  have hm : SDom μ (U := fun n => U n × Ball p n) (fun n u _ => 4 * K * im_m n u.1)
      (fun n u _ => 4 * K * im_m n u.1) :=
    SDom.refl fun n u _ => by have := H.im_m_pos n u.1; positivity
  have hs := (hm.add (d1.add d2)).det_mul (fun n u => 2 * cE K / (z n u.1).im)
    fun n u => by have := H.im_z n u.1; positivity
  have hs2 : SDom μ (U := fun n => U n × Ball p n) _ (fun n u _ => nrho z im_m φ n u.1) :=
    SDom.of_const_mul (8 * K * cE K) (fun n u _ => (H.nrho_pos n u.1).le)
      (hs.mono_right fun n u ω => by
        have hz := H.im_z n u.1
        have hφ := H.phi_nonneg n u.1
        have e : 8 * K * cE K * nrho z im_m φ n u.1 =
            2 * cE K / (z n u.1).im * (4 * K * (im_m n u.1 + φ n u.1)) := by
          unfold nrho; ring
        rw [e]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        nlinarith)
  refine SDom.whp_trans H.norm_Z (fun n u ω => ?_) (fun n u ω hω => ?_) hs2
  · have := H.im_z n u.1
    have := H.im_m_pos n u.1
    positivity
  · have hz := H.im_z n u.1
    have hω' : ‖(Z n ω).map Complex.ofReal‖ ≤ K := hω
    set J := Jmat (B n) (A n) (z n u.1) (Z n ω) with hJ
    -- one real vector
    have real_case : ∀ v : {v : Ix p n → ℝ // ∑ a, v a ^ 2 ≤ 1},
        vectorEnergy (J *ᵥ rv v.1) ≤ cE K / (z n u.1).im *
          (2 * K * im_m n u.1 + ‖rv v.1 ⬝ᵥ ((J - PiD n u.1) *ᵥ rv v.1)‖) := by
      intro v
      have hE := (le_max_left _ _).trans (originalPencil_full_energy _ _ _ (z n u.1)
        (real_symmetric_matrix_hermitian _ (H.symm_B n))
        (real_symmetric_matrix_hermitian _ (H.symm_A n))
        (real_matrix_adjoint_transpose (Z n ω)) hz (rv v.1) K (H.norm_A n) hω')
      rw [star_rv, energy_rv] at hE
      have hsplit : rv v.1 ⬝ᵥ (J *ᵥ rv v.1) = rv v.1 ⬝ᵥ (PiD n u.1 *ᵥ rv v.1) +
          rv v.1 ⬝ᵥ ((J - PiD n u.1) *ᵥ rv v.1) := by
        rw [← dotProduct_add, ← Matrix.add_mulVec, add_sub_cancel]
      have hPi : (rv v.1 ⬝ᵥ (PiD n u.1 *ᵥ rv v.1)).im ≤ K * im_m n u.1 := by
        have h1 := imaginaryPart_quadratic (PiD n u.1) (rv v.1)
        rw [star_rv] at h1
        have h2 := bilinear_norm_le_euclidean (rv v.1) (matrixImaginaryPart (PiD n u.1) *ᵥ rv v.1)
        have h3 := euclideanNorm_mulVec_le (matrixImaginaryPart (PiD n u.1)) (rv v.1)
        have h4 : euclideanNorm (rv v.1) ≤ 1 := by
          have h5 : euclideanNorm (rv v.1) ^ 2 ≤ 1 := by
            have := vectorEnergy_eq_norm_sq (rv v.1)
            rw [energy_rv] at this
            rw [euclideanNorm, ← this]; exact v.2
          nlinarith [euclideanNorm_nonneg (rv v.1)]
        have h0 := euclideanNorm_nonneg (rv v.1)
        rw [h1, Complex.norm_real] at h2
        have h6 : euclideanNorm (matrixImaginaryPart (PiD n u.1) *ᵥ rv v.1) ≤ K * im_m n u.1 := by
          refine h3.trans ((mul_le_of_le_one_right (norm_nonneg _) h4).trans (H.im_Pi n u.1))
        calc _ ≤ _ := Real.le_norm_self _
          _ ≤ _ := h2
          _ ≤ 1 * (K * im_m n u.1) := mul_le_mul h4 h6 (euclideanNorm_nonneg _) zero_le_one
          _ = _ := one_mul _
      have hIm : (rv v.1 ⬝ᵥ (J *ᵥ rv v.1)).im ≤ K * im_m n u.1 +
          ‖rv v.1 ⬝ᵥ ((J - PiD n u.1) *ᵥ rv v.1)‖ := by
        rw [hsplit, Complex.add_im]
        exact add_le_add hPi ((le_abs_self _).trans (Complex.abs_im_le_norm _))
      have h1 : (1 : ℝ) ≤ K * im_m n u.1 / (z n u.1).im := by
        rw [le_div_iff₀ hz, one_mul]; exact H.im_lower n u.1
      calc vectorEnergy (J *ᵥ rv v.1)
          ≤ cE K * ((rv v.1 ⬝ᵥ (J *ᵥ rv v.1)).im / (z n u.1).im + ∑ a, v.1 a ^ 2) := hE
        _ ≤ cE K * ((K * im_m n u.1 + ‖rv v.1 ⬝ᵥ ((J - PiD n u.1) *ᵥ rv v.1)‖) / (z n u.1).im +
              K * im_m n u.1 / (z n u.1).im) := by
            refine mul_le_mul_of_nonneg_left (add_le_add ?_ (v.2.trans h1)) hcE.le
            exact div_le_div_of_nonneg_right hIm hz.le
        _ = _ := by ring
    have hx : J *ᵥ u.2.1 = J *ᵥ rv (rePart u.2).1 + Complex.I • (J *ᵥ rv (imPart u.2).1) := by
      conv_lhs => rw [re_im_decomp u.2.1]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul]
      rfl
    have h1 := vectorEnergy_add_le (J *ᵥ rv (rePart u.2).1) (Complex.I • (J *ᵥ rv (imPart u.2).1))
    rw [vectorEnergy_smul, Complex.norm_I, one_pow, one_mul] at h1
    have h2 := real_case (rePart u.2)
    have h3 := real_case (imPart u.2)
    rw [hx]
    refine h1.trans ((add_le_add (mul_le_mul_of_nonneg_left h2 zero_le_two)
      (mul_le_mul_of_nonneg_left h3 zero_le_two)).trans (le_of_eq ?_))
    ring

/-! ### Conjugated resolvents and products -/

/-- `J` or its entrywise conjugate. -/
noncomputable def Standing.Jc {n : ℕ} (c : Bool) (J : Matrix (Ix p n) (Ix p n) ℂ) :
    Matrix (Ix p n) (Ix p n) ℂ := if c then J.map (starRingEnd ℂ) else J

/-- Conjugation maps the ball to itself. -/
def Standing.conjB {n : ℕ} (x : Ball p n) : Ball p n :=
  ⟨star x.1, by have : vectorEnergy (star x.1) = vectorEnergy x.1 := by simp [vectorEnergy]
                rw [this]; exact x.2⟩

theorem Standing.conj_mulVec {n : ℕ} (J : Matrix (Ix p n) (Ix p n) ℂ) (x : Ix p n → ℂ) :
    J.map (starRingEnd ℂ) *ᵥ x = star (J *ᵥ star x) := by
  ext a
  simp [Matrix.mulVec, dotProduct, mul_comm]

theorem Standing.energy_star {ι : Type*} [Fintype ι] (x : ι → ℂ) :
    vectorEnergy (star x) = vectorEnergy x := by simp [vectorEnergy]

/-- The resolvent and its entrywise conjugate satisfy the same stochastic energy bound. -/
theorem Standing.ward_type_conj (H : Standing μ p B A Z z PiD im_m φ K) :
    SDom μ (U := fun n => U n × Bool × Ball p n)
      (fun n u ω => vectorEnergy (Jc u.2.1 (Jmat (B n) (A n) (z n u.1) (Z n ω)) *ᵥ u.2.2.1))
      (fun n u _ => nrho z im_m φ n u.1) := by
  refine ((H.ward_type_core.comap (V := fun n => U n × Bool × Ball p n) fun n u =>
    (u.1, if u.2.1 then conjB u.2.2 else u.2.2))).mono_left fun n u ω => ?_
  obtain ⟨u, c, x⟩ := u
  cases c
  · simp [Jc]
  · simp [Jc, conj_mulVec, energy_star, conjB]

/-- The bilinear forms of `J` and of its entrywise conjugate over the unit ball are stochastically
dominated by `1 + φ`. -/
theorem Standing.entry_bound_conj (H : Standing μ p B A Z z PiD im_m φ K) :
    SDom μ (U := fun n => U n × Bool × Ball p n × Ball p n)
      (fun n u ω => ‖u.2.2.1.1 ⬝ᵥ (Jc u.2.1 (Jmat (B n) (A n) (z n u.1) (Z n ω)) *ᵥ
        u.2.2.2.1)‖) (fun n u _ => 1 + φ n u.1) := by
  refine ((H.entry_bound.comap (V := fun n => U n × Bool × Ball p n × Ball p n) fun n u =>
    (u.1, if u.2.1 then conjB u.2.2.1 else u.2.2.1,
      if u.2.1 then conjB u.2.2.2 else u.2.2.2))).mono_left fun n u ω => ?_
  obtain ⟨u, c, x, y⟩ := u
  cases c
  · simp [Jc]
  · simp only [Jc, ite_true, conj_mulVec, conjB]
    generalize Jmat (B n) (A n) (z n u) (Z n ω) *ᵥ star y.1 = w
    have e : x.1 ⬝ᵥ star w = star (star x.1 ⬝ᵥ w) := by
      simp [dotProduct]
    rw [e, norm_star]

omit [∀ n, IsProbabilityMeasure (μ n)] in
theorem Standing.Jc_symm (H : Standing μ p B A Z z PiD im_m φ K) {n : ℕ} (u : U n) (c : Bool) (ω : Ω n) :
    (Jc c (Jmat (B n) (A n) (z n u) (Z n ω)))ᵀ = Jc c (Jmat (B n) (A n) (z n u) (Z n ω)) := by
  have h := J_symm (H.symm_B n) (H.symm_A n) (H.im_z n u) (Z n ω)
  cases c
  · simpa [Jc] using h
  · simp only [Jc, ite_true]
    rw [← Matrix.transpose_map, h]

/-- Bilinear products of two resolvents with a bounded deterministic weight
are dominated by `nrho`, allowing either factor to be conjugated. -/
theorem Standing.product_two (H : Standing μ p B A Z z PiD im_m φ K) :
    SDom μ (U := fun n => U n × (Bool × Bool) × Ball p n × Ball p n × MBall p n)
      (fun n u ω => ‖u.2.2.1.1 ⬝ᵥ ((Jc u.2.1.1 (Jmat (B n) (A n) (z n u.1) (Z n ω)) *
        u.2.2.2.2.1 * Jc u.2.1.2 (Jmat (B n) (A n) (z n u.1) (Z n ω))) *ᵥ u.2.2.2.1.1)‖)
      (fun n u _ => nrho z im_m φ n u.1) := by
  have h1 := H.ward_type_conj.comap
    (V := fun n => U n × (Bool × Bool) × Ball p n × Ball p n × MBall p n)
    fun n u => (u.1, u.2.1.1, u.2.2.1)
  have h2 := H.ward_type_conj.comap
    (V := fun n => U n × (Bool × Bool) × Ball p n × Ball p n × MBall p n)
    fun n u => (u.1, u.2.1.2, u.2.2.2.1)
  refine SDom.of_const_mul 2 (fun n u _ => (H.nrho_pos n u.1).le)
    (((h1.add h2).mono_left fun n u ω => ?_).mono_right fun n u ω => by
      simp only; linarith)
  set J₁ := Jc u.2.1.1 (Jmat (B n) (A n) (z n u.1) (Z n ω)) with hJ1
  set J₂ := Jc u.2.1.2 (Jmat (B n) (A n) (z n u.1) (Z n ω))
  have e : u.2.2.1.1 ⬝ᵥ ((J₁ * u.2.2.2.2.1 * J₂) *ᵥ u.2.2.2.1.1) =
      (J₁ *ᵥ u.2.2.1.1) ⬝ᵥ (u.2.2.2.2.1 *ᵥ (J₂ *ᵥ u.2.2.2.1.1)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hJ1, H.Jc_symm]
  rw [e]
  have h3 := norm_dotProduct_le_energy (J₁ *ᵥ u.2.2.1.1)
    (u.2.2.2.2.1 *ᵥ (J₂ *ᵥ u.2.2.2.1.1))
  have h4 := vectorEnergy_mulVec_le u.2.2.2.2.1 (J₂ *ᵥ u.2.2.2.1.1) 1 zero_le_one u.2.2.2.2.2
  have h5 := vectorEnergy_nonneg (J₁ *ᵥ u.2.2.1.1)
  have h6 := vectorEnergy_nonneg (J₂ *ᵥ u.2.2.2.1.1)
  change _ ≤ vectorEnergy (J₁ *ᵥ u.2.2.1.1) + vectorEnergy (J₂ *ᵥ u.2.2.2.1.1)
  nlinarith

/-- A coordinate vector. -/
def Standing.eB {n : ℕ} (a : Ix p n) : Ball p n :=
  ⟨Pi.single a 1, by
    unfold vectorEnergy
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
    simp⟩

/-- `F` applied to a vector of the ball. -/
def Standing.mB {n : ℕ} (F : MBall p n) (x : Ball p n) : Ball p n :=
  ⟨F.1 *ᵥ x.1, by
    have := vectorEnergy_mulVec_le F.1 x.1 1 zero_le_one F.2
    have := x.2
    nlinarith⟩

/-- The transpose of a matrix of the ball. -/
def Standing.tB {n : ℕ} (F : MBall p n) : MBall p n := ⟨F.1ᵀ, (norm_transpose_le F.1).trans F.2⟩

/-- A word with three factors, expanded over the two inner labels. -/
theorem Standing.triple_expand {ι : Type*} [Fintype ι] [DecidableEq ι] (J₁ J₂ J₃ F₂ F₃ : Matrix ι ι ℂ)
    (hJ : J₁ᵀ = J₁) (x y : ι → ℂ) :
    x ⬝ᵥ ((J₁ * F₂ * J₂ * F₃ * J₃) *ᵥ y) =
      ∑ ab : ι × ι, ((F₂ᵀ *ᵥ Pi.single ab.1 1) ⬝ᵥ (J₂ *ᵥ (F₃ *ᵥ Pi.single ab.2 1))) *
        ((J₁ *ᵥ x) ab.1 * (J₃ *ᵥ y) ab.2) := by
  have e1 : ∀ a b, (F₂ᵀ *ᵥ Pi.single a 1) ⬝ᵥ (J₂ *ᵥ (F₃ *ᵥ Pi.single b 1)) =
      (F₂ * J₂ * F₃) a b := by
    intro a b
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, single_dotProduct, one_mul, Matrix.mulVec_single_one]
    rfl
  have e2 : x ⬝ᵥ ((J₁ * F₂ * J₂ * F₃ * J₃) *ᵥ y) =
      (J₁ *ᵥ x) ⬝ᵥ ((F₂ * J₂ * F₃) *ᵥ (J₃ *ᵥ y)) := by
    have e3 : J₁ * F₂ * J₂ * F₃ * J₃ = J₁ * ((F₂ * J₂ * F₃) * J₃) := by simp only [mul_assoc]
    rw [e3, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hJ]
  rw [e2, Fintype.sum_prod_type]
  simp only [e1]
  generalize F₂ * J₂ * F₃ = E
  generalize J₁ *ᵥ x = v
  generalize J₃ *ᵥ y = w
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- The outer double sum, by the arithmetic-geometric mean inequality. -/
theorem Standing.outer_sum_le {ι : Type*} [Fintype ι] (v w : ι → ℂ) :
    ∑ ab : ι × ι, ‖v ab.1‖ * ‖w ab.2‖ ≤
      (Fintype.card ι : ℝ) * (vectorEnergy v + vectorEnergy w) := by
  have h2 : ∀ ab : ι × ι, ‖v ab.1‖ * ‖w ab.2‖ ≤ ‖v ab.1‖ ^ 2 + ‖w ab.2‖ ^ 2 := by
    intro ab
    nlinarith [sq_nonneg (‖v ab.1‖ - ‖w ab.2‖), norm_nonneg (v ab.1), norm_nonneg (w ab.2)]
  refine (Finset.sum_le_sum fun ab _ => h2 ab).trans (le_of_eq ?_)
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, vectorEnergy]
  ring

/-- The index of the third product bound. -/
abbrev Standing.Tri (U : ℕ → Type*) (p : ℕ → ℕ) (n : ℕ) :=
  U n × (Bool × Bool × Bool) × (Ball p n × Ball p n) × (MBall p n × MBall p n)

omit [∀ n, IsProbabilityMeasure (μ n)] in
theorem Standing.card_pairs (H : Standing μ p B A Z z PiD im_m φ K) :
    ∀ᶠ n : ℕ in atTop, (Fintype.card (Ix p n × Ix p n) : ℝ) ≤ (n : ℝ) ^ (3 : ℝ) := by
  have hK := H.one_le
  filter_upwards [eventually_ge_atTop (Nat.ceil ((K + 2) ^ 2))] with n hn
  have h1 : (K + 2) ^ 2 ≤ (n : ℝ) := Nat.ceil_le.mp hn
  have h2 := H.aspect n
  have h3 : (Fintype.card (Ix p n × Ix p n) : ℝ) = ((p n : ℝ) + 2 * n) ^ 2 := by
    simp [Fintype.card_prod, Fintype.card_sum]; ring
  have h4 : (n : ℝ) ^ (3 : ℝ) = (n : ℝ) ^ 2 * n := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  rw [h3, h4]
  have h5 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h6 : (0 : ℝ) ≤ p n := Nat.cast_nonneg _
  calc ((p n : ℝ) + 2 * n) ^ 2 ≤ ((K + 2) * n) ^ 2 := by gcongr; linarith
    _ = (n : ℝ) ^ 2 * (K + 2) ^ 2 := by ring
    _ ≤ _ := by gcongr

omit [∀ n, IsProbabilityMeasure (μ n)] in
/-- The third product bound for abstract families: the middle entry is `≺ a`, the outer
energies are `≺ b`, and there are at most `C n` labels. -/
theorem Standing.three_abstract [∀ n, IsProbabilityMeasure (μ n)] {V : ℕ → Type*} {ι : ℕ → Type*}
    [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)] {C : ℝ} (hC : 0 ≤ C)
    (hcard : ∀ n, (Fintype.card (ι n) : ℝ) ≤ C * n)
    (hcard2 : ∀ᶠ n : ℕ in atTop, (Fintype.card (ι n × ι n) : ℝ) ≤ (n : ℝ) ^ (3 : ℝ))
    (J₁ J₂ J₃ : ∀ n, V n → Ω n → Matrix (ι n) (ι n) ℂ) (hJ : ∀ n v ω, (J₁ n v ω)ᵀ = J₁ n v ω)
    (F₂ F₃ : ∀ n, V n → Matrix (ι n) (ι n) ℂ) (x y : ∀ n, V n → ι n → ℂ)
    (a b : ∀ n, V n → ℝ) (ha : ∀ n v, 0 ≤ a n v) (hb : ∀ n v, 0 ≤ b n v)
    (hmid : SDom μ (U := fun n => V n × (ι n × ι n))
      (fun n v ω => ‖((F₂ n v.1)ᵀ *ᵥ Pi.single v.2.1 1) ⬝ᵥ
        (J₂ n v.1 ω *ᵥ (F₃ n v.1 *ᵥ Pi.single v.2.2 1))‖) (fun n v _ => a n v.1))
    (hE1 : SDom μ (fun n v ω => vectorEnergy (J₁ n v ω *ᵥ x n v)) (fun n v _ => b n v))
    (hE2 : SDom μ (fun n v ω => vectorEnergy (J₃ n v ω *ᵥ y n v)) (fun n v _ => b n v)) :
    SDom μ (fun n v ω => ‖x n v ⬝ᵥ ((J₁ n v ω * F₂ n v * J₂ n v ω * F₃ n v * J₃ n v ω) *ᵥ
      y n v)‖) (fun n v _ => a n v * (n * b n v)) := by
  have hprod := SDom.mul (U := fun n => V n × (ι n × ι n))
    (ξ' := fun n v ω => ‖(J₁ n v.1 ω *ᵥ x n v.1) v.2.1‖ * ‖(J₃ n v.1 ω *ᵥ y n v.1) v.2.2‖)
    (ζ' := fun n v ω => ‖(J₁ n v.1 ω *ᵥ x n v.1) v.2.1‖ * ‖(J₃ n v.1 ω *ᵥ y n v.1) v.2.2‖)
    (fun n v ω => mul_nonneg (norm_nonneg _) (norm_nonneg _)) (fun n v _ => ha n v.1) hmid
    (SDom.refl fun n v ω => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hsum := SDom.sum (μ := μ) (U := V) (V := fun n => ι n × ι n)
    (ξ := fun n v ab ω => ‖((F₂ n v)ᵀ *ᵥ Pi.single ab.1 1) ⬝ᵥ
        (J₂ n v ω *ᵥ (F₃ n v *ᵥ Pi.single ab.2 1))‖ *
      (‖(J₁ n v ω *ᵥ x n v) ab.1‖ * ‖(J₃ n v ω *ᵥ y n v) ab.2‖))
    (ζ := fun n v ab ω => a n v *
      (‖(J₁ n v ω *ᵥ x n v) ab.1‖ * ‖(J₃ n v ω *ᵥ y n v) ab.2‖)) 3 hcard2 hprod
  have hE := (hE1.add hE2).det_mul (fun n v => a n v * (C * n))
    fun n v => mul_nonneg (ha n v) (by positivity)
  have hE' := SDom.of_const_mul (μ := μ) (U := V)
    (ζ := fun n v _ => a n v * (n * b n v)) (2 * C)
    (fun n v _ => mul_nonneg (ha n v) (mul_nonneg (Nat.cast_nonneg n) (hb n v)))
    (hE.mono_right fun n v ω => le_of_eq (by ring))
  refine (hsum.mono_left fun n v ω => ?_).trans (hE'.mono_left fun n v ω => ?_)
  · rw [triple_expand _ _ _ _ _ (hJ n v ω)]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun ab _ => ?_))
    rw [norm_mul, norm_mul]
  · rw [← Finset.mul_sum, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((outer_sum_le _ _).trans ?_) (ha n v)
    exact mul_le_mul_of_nonneg_right (hcard n)
      (add_nonneg (vectorEnergy_nonneg _) (vectorEnergy_nonneg _))

/-- Bilinear products of three resolvents with bounded deterministic weights
are dominated by `(1+φ)*n*nrho`, allowing conjugated factors. -/
theorem Standing.product_three (H : Standing μ p B A Z z PiD im_m φ K) :
    SDom μ (U := Tri U p)
      (fun n u ω => ‖u.2.2.1.1.1 ⬝ᵥ ((Jc u.2.1.1 (Jmat (B n) (A n) (z n u.1) (Z n ω)) *
        u.2.2.2.1.1 * Jc u.2.1.2.1 (Jmat (B n) (A n) (z n u.1) (Z n ω)) * u.2.2.2.2.1 *
        Jc u.2.1.2.2 (Jmat (B n) (A n) (z n u.1) (Z n ω))) *ᵥ u.2.2.1.2.1)‖)
      (fun n u _ => (1 + φ n u.1) * (n * nrho z im_m φ n u.1)) := by
  have hK := H.one_le
  have hmid := H.entry_bound_conj.comap (V := fun n => Tri U p n × (Ix p n × Ix p n))
      fun n u => (u.1.1, u.1.2.1.2.1, mB (tB u.1.2.2.2.1) (eB u.2.1), mB u.1.2.2.2.2 (eB u.2.2))
  have hE1 := H.ward_type_conj.comap (V := Tri U p) fun n u => (u.1, u.2.1.1, u.2.2.1.1)
  have hE2 := H.ward_type_conj.comap (V := Tri U p) fun n u => (u.1, u.2.1.2.2, u.2.2.1.2)
  exact three_abstract (μ := μ) (V := Tri U p) (ι := Ix p) (C := K + 2) (by linarith)
    (fun n => by
      have := H.aspect n
      simp [Fintype.card_sum]; linarith)
    H.card_pairs
    (fun n u ω => Jc u.2.1.1 (Jmat (B n) (A n) (z n u.1) (Z n ω)))
    (fun n u ω => Jc u.2.1.2.1 (Jmat (B n) (A n) (z n u.1) (Z n ω)))
    (fun n u ω => Jc u.2.1.2.2 (Jmat (B n) (A n) (z n u.1) (Z n ω)))
    (fun n u ω => H.Jc_symm u.1 _ ω)
    (fun n u => u.2.2.2.1.1) (fun n u => u.2.2.2.2.1)
    (fun n u => u.2.2.1.1.1) (fun n u => u.2.2.1.2.1)
    (fun n u => 1 + φ n u.1) (fun n u => nrho z im_m φ n u.1)
    (fun n u => by have := H.phi_nonneg n u.1; linarith) (fun n u => (H.nrho_pos n u.1).le)
    hmid hE1 hE2

/-! ### Weighted row and column energies -/

/-- The sum of the row and column energies of a resolvent with bounded weights
on both sides is dominated by `nrho` on the Euclidean unit ball. -/
theorem Standing.ward_type (H : Standing μ p B A Z z PiD im_m φ K) :
    SDom μ (U := fun n => U n × (MBall p n × MBall p n) × Ball p n)
      (fun n u ω => ∑ a : Ix p n,
        (‖(u.2.2.1 ᵥ* (u.2.1.1.1 * Jmat (B n) (A n) (z n u.1) (Z n ω) * u.2.1.2.1)) a‖ ^ 2 +
          ‖((u.2.1.1.1 * Jmat (B n) (A n) (z n u.1) (Z n ω) * u.2.1.2.1) *ᵥ u.2.2.1) a‖ ^ 2))
      (fun n u _ => nrho z im_m φ n u.1) := by
  have h1 := H.ward_type_core.comap (V := fun n => U n × (MBall p n × MBall p n) × Ball p n)
    fun n u => (u.1, mB (tB u.2.1.1) u.2.2)
  have h2 := H.ward_type_core.comap (V := fun n => U n × (MBall p n × MBall p n) × Ball p n)
    fun n u => (u.1, mB u.2.1.2 u.2.2)
  refine SDom.of_const_mul 2 (fun n u _ => (H.nrho_pos n u.1).le)
    (((h1.add h2).mono_left fun n u ω => ?_).mono_right fun n u ω => by
      simp only; linarith)
  have hs := J_symm (H.symm_B n) (H.symm_A n) (H.im_z n u.1) (Z n ω)
  generalize Jmat (B n) (A n) (z n u.1) (Z n ω) = J at hs ⊢
  rw [Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · have e : u.2.2.1 ᵥ* (u.2.1.1.1 * J * u.2.1.2.1) =
        (J *ᵥ (u.2.1.1.1ᵀ *ᵥ u.2.2.1)) ᵥ* u.2.1.2.1 := by
      rw [Matrix.mulVec_transpose, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul,
        ← Matrix.mulVec_transpose J, hs]
    rw [e]
    have := vectorEnergy_vecMul_le u.2.1.2.1 (J *ᵥ (u.2.1.1.1ᵀ *ᵥ u.2.2.1)) zero_le_one u.2.1.2.2
    rwa [one_pow, one_mul] at this
  · have e : (u.2.1.1.1 * J * u.2.1.2.1) *ᵥ u.2.2.1 =
        u.2.1.1.1 *ᵥ (J *ᵥ (u.2.1.2.1 *ᵥ u.2.2.1)) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_assoc]
    rw [e]
    have := vectorEnergy_mulVec_le u.2.1.1.1 (J *ᵥ (u.2.1.2.1 *ᵥ u.2.2.1)) 1 zero_le_one u.2.1.1.2
    rwa [one_pow, one_mul] at this

end StandingBounds

end AnisotropicLocalLaws
