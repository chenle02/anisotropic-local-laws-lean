import AnisotropicLocalLaws.BoundedSupport.Iteration

/-! # Initial local laws at height at least one

`norm_Gres_le` and `im_mn_ge` bound the physical resolvent and its normalized trace.
`Model.residual_init` controls the residuals at height at least one.
`Model.local_law_init` gives the initial anisotropic and averaged laws under scalar stability.
-/


open MeasureTheory Filter Finset
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section Det
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ} {z : ℂ}

/-- `J_{[11]} = G`. -/
theorem blk11_J (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) :
    blk11 (Jmat B A z Z) = Gres B A z Z := by
  rw [J_block hB hA hz]
  ext i j
  simp [D0, Wmat, schurFactorCol, colPair, Matrix.mul_apply, Matrix.fromBlocks, Matrix.one_apply]

omit [DecidableEq n] in
/-- `‖G‖ ≤ 1/η`. -/
theorem norm_Gres_le (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) :
    ‖Gres B A z Z‖ ≤ z.im⁻¹ :=
  hermitian_shift_inverse_norm _ z (physical_quadratic_isHermitian _ _ _
    (real_symmetric_matrix_hermitian B hB) (real_symmetric_matrix_hermitian A hA)
    (real_matrix_adjoint_transpose Z)) hz

/-- `|m_n| ≤ (p/n)/η`. -/
theorem norm_mn_le (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) :
    ‖mn B A z Z‖ ≤ (Fintype.card n : ℝ)⁻¹ * ((Fintype.card p : ℝ) * z.im⁻¹) := by
  rw [mn, blk11_J hB hA hz, norm_mul, ninv, norm_inv, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ((norm_trace_le _).trans ?_) (by positivity)
  exact mul_le_mul_of_nonneg_left (norm_Gres_le hB hA hz Z) (Nat.cast_nonneg _)

theorem energy_single_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    vectorEnergy (Pi.single i (1 : ℂ) : ι → ℂ) = 1 := by
  rw [vectorEnergy, Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
  simp

/-- `Im G_{ii} = η Σ_a |G_{ai}|²` (`ward_I1` at the basis vector). -/
theorem im_G_diag (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) (i : p) :
    (Gres B A z Z i i).im = z.im * vectorEnergy (Gres B A z Z *ᵥ Pi.single i 1) := by
  have h := ward_I1 hB hA hz Z (Pi.single (lab1 i : Idx p n) (1 : ℝ))
  have e1 : rv (Pi.single (lab1 i : Idx p n) (1 : ℝ)) = Pi.single (lab1 i) (1 : ℂ) := by
    ext b; by_cases hb : b = lab1 i
    · subst hb; simp [rv]
    · simp [rv, hb]
  rw [e1] at h
  have e2 : (Jmat B A z Z *ᵥ Pi.single (lab1 i : Idx p n) 1) ∘ Sum.inl =
      Gres B A z Z *ᵥ Pi.single i 1 := by
    ext a
    simp only [Function.comp, Matrix.mulVec_single_one]
    rw [← blk11_J hB hA hz Z]
    rfl
  have e3 : Pi.single (lab1 i : Idx p n) (1 : ℂ) ⬝ᵥ (Jmat B A z Z *ᵥ Pi.single (lab1 i) 1) =
      Gres B A z Z i i := by
    rw [Matrix.mulVec_single_one, single_one_dotProduct, ← blk11_J hB hA hz Z]
    rfl
  rw [e2, e3] at h
  rw [h]; field_simp

/-- `Im m_n ≥ (p/n) η/‖ZᵀAZ + B - z‖²`. -/
theorem im_mn_ge [Nonempty p] (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) :
    (Fintype.card n : ℝ)⁻¹ * ((Fintype.card p : ℝ) *
        (z.im / ‖physicalShift (cx B) (cx A) (cx Z) z‖ ^ 2)) ≤ (mn B A z Z).im := by
  set P := physicalShift (cx B) (cx A) (cx Z) z
  have hH : (cx B + (cx Z)ᵀ * cx A * cx Z).IsHermitian :=
    physical_quadratic_isHermitian _ _ _ (real_symmetric_matrix_hermitian B hB)
      (real_symmetric_matrix_hermitian A hA) (real_matrix_adjoint_transpose Z)
  have hU : IsUnit P := hermitian_upper_shift_isUnit _ z hH hz
  have hPG : P * Gres B A z Z = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hU)
  have hcol : ∀ i : p, z.im / ‖P‖ ^ 2 ≤ (Gres B A z Z i i).im := by
    intro i
    rw [im_G_diag hB hA hz Z i]
    set c := Gres B A z Z *ᵥ Pi.single i 1
    have h1 : P *ᵥ c = Pi.single i 1 := by
      rw [Matrix.mulVec_mulVec, hPG, Matrix.one_mulVec]
    have h2 := vectorEnergy_mulVec_le P c ‖P‖ (norm_nonneg _) le_rfl
    rw [h1, energy_single_eq] at h2
    have hP : 0 < ‖P‖ ^ 2 := by
      rcases (sq_nonneg ‖P‖).lt_or_eq with h | h
      · exact h
      · rw [← h, zero_mul] at h2; linarith
    rw [div_le_iff₀ hP]
    nlinarith
  have hn : ninv n = (((Fintype.card n : ℝ)⁻¹ : ℝ) : ℂ) := by simp [ninv]
  rw [mn, blk11_J hB hA hz Z, hn, Complex.im_ofReal_mul, Matrix.trace, Complex.im_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc (Fintype.card p : ℝ) * (z.im / ‖P‖ ^ 2) = ∑ _i : p, z.im / ‖P‖ ^ 2 := by simp
    _ ≤ ∑ i : p, (Matrix.diag (Gres B A z Z) i).im := Finset.sum_le_sum fun i _ => hcol i

/-- `‖ZᵀAZ + B - z‖ ≤ ‖B‖ + ‖A‖‖Z‖² + |z|`. -/
theorem norm_shift_le [Nonempty p] (Z : Matrix n p ℝ) :
    ‖physicalShift (cx B) (cx A) (cx Z) z‖ ≤ ‖cx B‖ + ‖cx A‖ * ‖cx Z‖ ^ 2 + ‖z‖ := by
  have hZt : ‖(cx Z)ᵀ‖ = ‖cx Z‖ := by
    rw [← real_matrix_adjoint_transpose Z, Matrix.l2_opNorm_conjTranspose]
  unfold physicalShift
  refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl ?_)) ?_)
  · calc ‖(cx Z)ᵀ * cx A * cx Z‖ ≤ ‖(cx Z)ᵀ‖ * ‖cx A‖ * ‖cx Z‖ :=
          (Matrix.l2_opNorm_mul _ _).trans
            (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
      _ = ‖cx A‖ * ‖cx Z‖ ^ 2 := by rw [hZt]; ring
  · refine (norm_smul_le _ _).trans ?_
    rw [norm_one, mul_one]

end Det

/-- **The numerical-range bound:** for real symmetric `A`, `Im u ≥ c > 0` and `|u| ≤ Y`,
`‖(I + uA)⁻¹‖ ≤ 1/c'` with `c' = min(1/2, c/(2Y))`. -/
theorem norm_Rof_le_of_im {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : Aᵀ = A) {u : ℂ} {c Y : ℝ} (hc : 0 < c) (hY : 0 < Y) (hu : c ≤ u.im) (hY' : ‖u‖ ≤ Y) :
    ‖Rof A u‖ ≤ (min (1 / 2) (c / (2 * Y)))⁻¹ := by
  set c' := min (1 / 2) (c / (2 * Y))
  have hc' : 0 < c' := lt_min (by norm_num) (by positivity)
  set X : Matrix n n ℂ := 1 + u • cx A
  have hU : IsUnit X := isUnit_one_add_smul hA (by linarith)
  have hXX : X * X⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hU)
  have hHerm : (cx A).IsHermitian := real_symmetric_matrix_hermitian A hA
  -- the numerical range: `|w*(I + uA)w| ≥ c' |w|²`
  have key : ∀ w : n → ℂ, c' ^ 2 * vectorEnergy w ≤ vectorEnergy (X *ᵥ w) := by
    intro w
    set E := vectorEnergy w
    set s := star w ⬝ᵥ (cx A *ᵥ w)
    have hs : s.im = 0 := hHerm.im_star_dotProduct_mulVec_self w
    have hE : star w ⬝ᵥ w = (E : ℂ) := by
      simp only [E, vectorEnergy, dotProduct, Pi.star_apply, Complex.ofReal_sum,
        Complex.ofReal_pow]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Complex.conj_mul']; rfl
    have hform : star w ⬝ᵥ (X *ᵥ w) = (E : ℂ) + u * s := by
      simp only [X, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul, hE, s]
    have hE0 : 0 ≤ E := vectorEnergy_nonneg w
    have hlow : c' * E ≤ ‖star w ⬝ᵥ (X *ᵥ w)‖ := by
      rw [hform]
      have hsr : s = (s.re : ℂ) := by
        apply Complex.ext <;> simp [hs]
      by_cases hr : ‖u‖ * |s.re| ≤ E / 2
      · have : ‖(E : ℂ) + u * s‖ ≥ E - ‖u‖ * |s.re| := by
          have h1 : ‖(E : ℂ)‖ = E := by rw [Complex.norm_real, Real.norm_of_nonneg hE0]
          have h2 : ‖u * s‖ = ‖u‖ * |s.re| := by
            rw [norm_mul, hsr, Complex.norm_real, Real.norm_eq_abs]; simp
          have := norm_sub_norm_le ((E : ℂ)) (-(u * s))
          rw [sub_neg_eq_add, norm_neg] at this
          linarith
        have : c' ≤ 1 / 2 := min_le_left _ _
        nlinarith
      · rw [not_le] at hr
        have hu0 : 0 < ‖u‖ := by
          rcases (norm_nonneg u).lt_or_eq with h | h
          · exact h
          · rw [← h, zero_mul] at hr; linarith
        have hsE : E / (2 * Y) ≤ |s.re| := by
          rw [div_le_iff₀ (by positivity)]
          have : E < 2 * (‖u‖ * |s.re|) := by linarith
          nlinarith [abs_nonneg s.re]
        have him : |((E : ℂ) + u * s).im| = u.im * |s.re| := by
          rw [hsr]; simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im,
            Complex.ofReal_re, zero_add, mul_zero]
          rw [abs_mul, abs_of_pos (by linarith : 0 < u.im)]
        have h1 : |((E : ℂ) + u * s).im| ≤ ‖(E : ℂ) + u * s‖ := Complex.abs_im_le_norm _
        have h2 : c' ≤ c / (2 * Y) := min_le_right _ _
        have h3 : c' * E ≤ c * (E / (2 * Y)) := by
          calc c' * E ≤ c / (2 * Y) * E := mul_le_mul_of_nonneg_right h2 hE0
            _ = c * (E / (2 * Y)) := by ring
        have h4 : c * (E / (2 * Y)) ≤ u.im * |s.re| :=
          mul_le_mul hu hsE (by positivity) (by linarith)
        linarith
    -- AM-GM with weight `c'`
    have hamgm := norm_dotProduct_le_energy ((c' : ℂ) • star w) (X *ᵥ w)
    rw [smul_dotProduct, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc'.le] at hamgm
    have hE2 : vectorEnergy ((c' : ℂ) • star w) = c' ^ 2 * E := by
      rw [vectorEnergy_smul, Complex.norm_real, Real.norm_of_nonneg hc'.le, Standing.energy_star]
    rw [hE2] at hamgm
    nlinarith
  apply matrix_norm_le_of_energy _ _ (inv_nonneg.mpr hc'.le)
  intro v
  have h := key (X⁻¹ *ᵥ v)
  rw [Matrix.mulVec_mulVec, hXX, Matrix.one_mulVec] at h
  rw [inv_pow]
  rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  show vectorEnergy (X⁻¹ *ᵥ v) * c' ^ 2 ≤ vectorEnergy v
  linarith


/-! ### Deterministic bounds on the initial domain -/

section ModelInit
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {U : ℕ → Type*} {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {z : ∀ n, U n → ℂ} {φ : ∀ n, U n → ℝ} {K : ℝ}

/-- The lower bound `c_I` for `Im m_n` on `η ≥ 1`, `‖Z‖ ≤ K`. -/
noncomputable def cIm (K : ℝ) : ℝ := K⁻¹ * (1 / (K + K * K ^ 2 + K) ^ 2)

theorem cIm_pos {K : ℝ} (hK : 1 ≤ K) : 0 < cIm K := by
  unfold cIm; have : 0 < K := by linarith
  positivity

/-- **`Im m_n ≥ c_I`** for `η ≥ 1` and `‖Z‖ ≤ K` (with `|z| ≤ K`, `‖A‖, ‖B‖ ≤ K`, `n ≤ Kp`). -/
theorem Model.im_mn_lower (H : Model μ p B A Z z φ K) {n : ℕ} (u : U n) (ω : Ω n)
    (hη : 1 ≤ (z n u).im) (hZ : ‖cx (Z n ω)‖ ≤ K) :
    cIm K ≤ (mn (B n) (A n) (z n u) (Z n ω)).im := by
  obtain ⟨h1, h2⟩ := H.nonempty u
  have hK : 1 ≤ K := H.one_le
  have hK0 : 0 < K := by linarith
  have hz := H.im_z n u
  have hm := im_mn_ge (H.symm_B n) (H.symm_A n) hz (Z n ω)
  have hP := norm_shift_le (B := B n) (A := A n) (z := z n u) (Z n ω)
  have hP' : ‖physicalShift (cx (B n)) (cx (A n)) (cx (Z n ω)) (z n u)‖ ≤ K + K * K ^ 2 + K := by
    have := H.norm_B n; have := H.norm_A n; have := H.norm_z n u
    have : ‖cx (A n)‖ * ‖cx (Z n ω)‖ ^ 2 ≤ K * K ^ 2 :=
      mul_le_mul (H.norm_A n) (pow_le_pow_left₀ (norm_nonneg _) hZ 2) (by positivity) hK0.le
    linarith
  rw [Fintype.card_fin, Fintype.card_fin] at hm
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast H.pos n u
  have hpn : K⁻¹ ≤ (n : ℝ)⁻¹ * (p n : ℝ) := by
    rw [inv_mul_eq_div, le_div_iff₀ (by linarith), inv_mul_eq_div, div_le_iff₀ hK0]
    linarith [H.aspect_low n]
  set P := ‖physicalShift (cx (B n)) (cx (A n)) (cx (Z n ω)) (z n u)‖
  have hPpos : 0 < P := by

    by_contra hc
    have h0 : P = 0 := le_antisymm (not_lt.mp hc) (norm_nonneg _)
    have hU : IsUnit (physicalShift (cx (B n)) (cx (A n)) (cx (Z n ω)) (z n u)) :=
      hermitian_upper_shift_isUnit _ _ (physical_quadratic_isHermitian _ _ _
        (real_symmetric_matrix_hermitian _ (H.symm_B n))
        (real_symmetric_matrix_hermitian _ (H.symm_A n)) (real_matrix_adjoint_transpose _)) hz
    have := norm_eq_zero.mp h0
    rw [this] at hU
    exact not_isUnit_zero hU
  have hq : 1 / (K + K * K ^ 2 + K) ^ 2 ≤ (z n u).im / P ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : P ^ 2 ≤ (K + K * K ^ 2 + K) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hP' 2
    nlinarith
  calc cIm K = K⁻¹ * (1 / (K + K * K ^ 2 + K) ^ 2) := rfl
    _ ≤ (n : ℝ)⁻¹ * (p n : ℝ) * ((z n u).im / P ^ 2) :=
        mul_le_mul hpn hq (by positivity) (by positivity)
    _ = (n : ℝ)⁻¹ * ((p n : ℝ) * ((z n u).im / P ^ 2)) := by ring
    _ ≤ _ := hm

/-- `|m_n| ≤ K` for `η ≥ 1`. -/
theorem Model.norm_mn_upper (H : Model μ p B A Z z φ K) {n : ℕ} (u : U n) (ω : Ω n)
    (hη : 1 ≤ (z n u).im) : ‖mn (B n) (A n) (z n u) (Z n ω)‖ ≤ K := by
  have h := norm_mn_le (H.symm_B n) (H.symm_A n) (H.im_z n u) (Z n ω)
  rw [Fintype.card_fin, Fintype.card_fin] at h
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast H.pos n u
  refine h.trans ?_
  have h1 : (z n u).im⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hη
  have h2 : (n : ℝ)⁻¹ * (p n : ℝ) ≤ K := by
    rw [inv_mul_le_iff₀ (by linarith)]; linarith [H.aspect n]
  calc (n : ℝ)⁻¹ * ((p n : ℝ) * (z n u).im⁻¹) = (n : ℝ)⁻¹ * (p n : ℝ) * (z n u).im⁻¹ := by ring
    _ ≤ K * 1 := mul_le_mul h2 h1 (by positivity) (by linarith [H.one_le])
    _ = K := mul_one K

/-- The bound `K_R` for `‖R~‖` on `η ≥ 1`, `‖Z‖ ≤ K`. -/
noncomputable def KR (K : ℝ) : ℝ := (min (1 / 2) (cIm K / (2 * K)))⁻¹

/-- **`‖R~‖ ≤ K_R`** for `η ≥ 1` and `‖Z‖ ≤ K`. -/
theorem Model.RtT_le_init (H : Model μ p B A Z z φ K) {n : ℕ} (u : U n) (ω : Ω n)
    (hη : 1 ≤ (z n u).im) (hZ : ‖cx (Z n ω)‖ ≤ K) : ‖RtT B A z Z n u ω‖ ≤ KR K := by
  have hK : 1 ≤ K := H.one_le
  exact norm_Rof_le_of_im (H.symm_A n) (cIm_pos hK) (by linarith)
    (H.im_mn_lower u ω hη hZ) (H.norm_mn_upper u ω hη)

/-- **`‖M~‖ ≤ 1`** for `η ≥ 1` (`Im q_n ≤ 0`). -/
theorem Model.MtT_le_init (H : Model μ p B A Z z φ K) {n : ℕ} (u : U n) (ω : Ω n)
    (hη : 1 ≤ (z n u).im) : ‖MtT B A z Z n u ω‖ ≤ 1 :=
  (norm_Mof_le (H.symm_B n) (H.im_z n u)
    (qn_im_nonpos (H.symm_B n) (H.symm_A n) (H.im_z n u) (Z n ω))).trans
    (inv_le_one_of_one_le₀ hη)

/-- The bound for `‖J - Π‖` on `η ≥ 1`, `‖Z‖ ≤ K`. -/
noncomputable def KJ (K : ℝ) : ℝ := (1 + K) + (1 + (1 + K ^ 2) * K ^ 2) + 40 * K ^ 11

theorem Model.norm_JmP_init [∀ n, IsProbabilityMeasure (μ n)] (H : Model μ p B A Z z φ K)
    {n : ℕ} (u : U n) (ω : Ω n) (hη : 1 ≤ (z n u).im) (hZ : ‖cx (Z n ω)‖ ≤ K) :
    ‖JmP B A z Z n u ω‖ ≤ KJ K := by
  have S := H.standing (μ := μ)
  have hK : 1 ≤ K := H.one_le
  have hJ := norm_J_le (H.symm_B n) (H.symm_A n) (H.im_z n u) (Z n ω)
  have hD := norm_D0_le (p := Fin (p n)) (A n)
  have hW := norm_W_sq_le (A n) (Z n ω)
  have hA := H.norm_A n
  have hW' : ‖Wmat (A n) (Z n ω)‖ ^ 2 / (z n u).im ≤ 1 + (1 + K ^ 2) * K ^ 2 := by
    refine (div_le_self (sq_nonneg _) hη).trans (hW.trans ?_)
    have h1 : ‖(A n).map Complex.ofReal‖ ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hA 2
    have h2 : ‖(Z n ω).map Complex.ofReal‖ ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hZ 2
    nlinarith [sq_nonneg ‖(Z n ω).map Complex.ofReal‖]
  unfold JmP KJ
  refine (norm_sub_le _ _).trans ?_
  have hPi := S.norm_Pi n u
  have : ‖(D0 (A n) : Matrix (Ix p n) (Ix p n) ℂ)‖ ≤ 1 + K := hD.trans (by linarith)
  linarith

end ModelInit


/-! ### Initial stochastic bounds -/

section Step2
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {U : ℕ → Type*} {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {z : ∀ n, U n → ℂ} {φ : ∀ n, U n → ℝ} {K : ℝ}

/-- At height at least one, the linearized resolvent error has bounded stochastic size. -/
theorem Model.close_one (H : Model μ p B A Z z φ K) (hη0 : ∀ n u, 1 ≤ (z n u).im) :
    ODomMat μ (fun n u ω => Jmat (B n) (A n) (z n u) (Z n ω) -
      Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u))) (fun _ _ _ => 1) := by
  have hK : 1 ≤ K := H.one_le
  have hKJ : 0 ≤ KJ K := by unfold KJ; positivity
  refine odom_of_ball (ζ := fun _ _ => 1) (SDom.of_const_mul (KJ K) (fun _ _ _ => zero_le_one) ?_)
  refine SDom.of_whp H.norm_Z (fun _ _ _ => by simpa using hKJ) fun n v ω hω => ?_
  have hZ : ‖cx (Z n ω)‖ ≤ K := hω
  have hf := norm_form_le v.2.1.2 v.2.2.2 (JmP B A z Z n v.1 ω)
  change ‖v.2.1.1 ⬝ᵥ (JmP B A z Z n v.1 ω *ᵥ v.2.2.1)‖ ≤ 1 * ‖JmP B A z Z n v.1 ω‖ at hf
  rw [one_mul] at hf
  exact le_of_le_of_eq (hf.trans (H.norm_JmP_init v.1 ω (hη0 n v.1) hZ)) (mul_one _).symm

/-- At height at least one, both scalar residuals are dominated by the square of
the profile with initial control parameter one. -/
theorem Model.residual_init {χ : ℕ → ℝ} {C4 cχ : ℝ}
    (H : Model μ p B A Z z φ K) (E : Entries μ p Z χ C4 cχ) (hη0 : ∀ n u, 1 ≤ (z n u).im)
    (hs0 : ∀ᶠ n : ℕ in atTop, 2 * χ n ≤ (n : ℝ) ^ (-cχ))
    {τ c δ₀ Cm : ℝ} (hδ₀ : 0 < δ₀) (hδ : 4 * δ₀ < min c (τ / 2)) (hCm : 0 ≤ Cm)
    (hη : ∀ᶠ n : ℕ in atTop, ∀ u, (n : ℝ) ^ (-1 + τ) ≤ (z n u).im)
    (hm : ∀ n u, (mdet (B n) (A n) (z n u)).im ≤ Cm)
    (hχ : ∀ᶠ n : ℕ in atTop, χ n ≤ (n : ℝ) ^ (-c)) :
    SDom μ (fun n u ω =>
        ‖Resid (B n) (A n) (mn (B n) (A n) (z n u) (Z n ω)) (z n u)‖ +
          ‖phi (A n) (mn (B n) (A n) (z n u) (Z n ω)) - qn (B n) (A n) (z n u) (Z n ω)‖)
      (fun n u _ => PhiT z (fun n u => (mdet (B n) (A n) (z n u)).im) (fun _ _ => 1) χ n u ^ 2) := by
  have hK : 1 ≤ K := H.one_le
  have hτ : 0 < τ := by have := min_le_right c (τ / 2); linarith
  have H1 := H.withPhi (φ' := fun _ _ => 1) (fun _ _ => zero_le_one) (H.close_one hη0)
  have hρ := rho2_le_one_of z (fun n u => (mdet (B n) (A n) (z n u)).im) (fun _ _ => 1) hτ hCm hη
    hm (Eventually.of_forall fun _ _ => le_rfl)
  have hs : ∀ᶠ n : ℕ in atTop, ∀ u : U n, (1 + 1) * χ n ≤ (n : ℝ) ^ (-cχ) := by
    filter_upwards [hs0] with n h u; linarith
  have hη1 : ∀ᶠ n : ℕ in atTop, ∀ u, (n : ℝ)⁻¹ ≤ (z n u).im := by
    filter_upwards [eventually_one_le_natCast] with n hn u
    exact (inv_le_one_of_one_le₀ hn).trans (hη0 n u)
  have hφ : ∀ᶠ n : ℕ in atTop, ∀ u : U n, (1 : ℝ) ≤ (n : ℝ) ^ δ₀ := by
    filter_upwards [eventually_one_le_natCast] with n hn u
    exact Real.one_le_rpow hn hδ₀.le
  have hR := H1.residual_bounds E hρ hs hη1 hδ₀ hδ hCm hη hm hχ hφ (K' := max 1 (KR K))
    (le_max_left _ _)
  refine SDom.whp_trans H.norm_Z (fun n u ω => by split_ifs <;> positivity) (fun n u ω hω => ?_) hR
  have hZ : ‖cx (Z n ω)‖ ≤ K := hω
  have h1 : ‖MtT B A z Z n u ω‖ ≤ max 1 (KR K) :=
    (H.MtT_le_init u ω (hη0 n u)).trans (le_max_left _ _)
  have h2 : ‖RtT B A z Z n u ω‖ ≤ max 1 (KR K) :=
    (H.RtT_le_init u ω (hη0 n u) hZ).trans (le_max_right _ _)
  simp only [h1, h2, and_self, ite_true, le_refl]

omit [∀ n, IsProbabilityMeasure (μ n)] in
/-- Between vectors in the Euclidean unit ball, the perturbed Dyson identity bounds
the resolvent error by the forcing and scalar errors times projected resolvent terms. -/
theorem Model.dyson_iii_le (H : Model μ p B A Z z φ K) (n : ℕ) (v : Ux U p n) (ω : Ω n) :
    ‖v.2.1.1 ⬝ᵥ (JmP B A z Z n v.1 ω *ᵥ v.2.2.1)‖ ≤
      ‖v.2.1.1 ⬝ᵥ ((PiM B A z n v.1 * Ups (B n) (A n) (z n v.1) (Z n ω)) *ᵥ v.2.2.1)‖ +
        (‖qn (B n) (A n) (z n v.1) (Z n ω) - phi (A n) (mdet (B n) (A n) (z n v.1))‖ +
          ‖mn (B n) (A n) (z n v.1) (Z n ω) - mdet (B n) (A n) (z n v.1)‖) *
        (‖v.2.1.1 ⬝ᵥ ((PiM B A z n v.1 * P1 * Jmat (B n) (A n) (z n v.1) (Z n ω)) *ᵥ v.2.2.1)‖ +
          ‖v.2.1.1 ⬝ᵥ ((PiM B A z n v.1 * P2 * Jmat (B n) (A n) (z n v.1) (Z n ω)) *ᵥ
            v.2.2.1)‖) := by
  obtain ⟨i1, i2⟩ := H.nonempty v.1
  have hd := perturbed_dyson_iii (H.symm_B n) (H.symm_A n) (H.im_z n v.1) (Z n ω)
    (mdet_spec (H.symm_B n) (H.symm_A n) (H.im_z n v.1))
  set x := v.2.1.1
  set y := v.2.2.1
  set a := phi (A n) (mdet (B n) (A n) (z n v.1)) - qn (B n) (A n) (z n v.1) (Z n ω)
  set b := mn (B n) (A n) (z n v.1) (Z n ω) - mdet (B n) (A n) (z n v.1)
  set M1 := PiM B A z n v.1 * Ups (B n) (A n) (z n v.1) (Z n ω)
  set M2 := PiM B A z n v.1 * P1 * Jmat (B n) (A n) (z n v.1) (Z n ω)
  set M3 := PiM B A z n v.1 * P2 * Jmat (B n) (A n) (z n v.1) (Z n ω)
  have e : x ⬝ᵥ (JmP B A z Z n v.1 ω *ᵥ y) =
      -(x ⬝ᵥ (M1 *ᵥ y)) + a * (x ⬝ᵥ (M2 *ᵥ y)) + b * (x ⬝ᵥ (M3 *ᵥ y)) := by
    rw [JmP, hd]
    simp only [Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_neg, dotProduct_smul, smul_eq_mul]
  have ha : ‖a‖ = ‖qn (B n) (A n) (z n v.1) (Z n ω) - phi (A n) (mdet (B n) (A n) (z n v.1))‖ :=
    norm_sub_rev _ _
  rw [e, ← ha]
  have h1 := norm_nonneg (x ⬝ᵥ (M2 *ᵥ y))
  have h2 := norm_nonneg (x ⬝ᵥ (M3 *ᵥ y))
  have h3 := norm_nonneg a
  have h4 := norm_nonneg b
  calc ‖-(x ⬝ᵥ (M1 *ᵥ y)) + a * (x ⬝ᵥ (M2 *ᵥ y)) + b * (x ⬝ᵥ (M3 *ᵥ y))‖
      ≤ ‖x ⬝ᵥ (M1 *ᵥ y)‖ + ‖a‖ * ‖x ⬝ᵥ (M2 *ᵥ y)‖ + ‖b‖ * ‖x ⬝ᵥ (M3 *ᵥ y)‖ := by
        refine (norm_add_le _ _).trans ?_
        refine add_le_add ((norm_add_le _ _).trans ?_) (norm_mul_le _ _)
        rw [norm_neg]; exact add_le_add le_rfl (norm_mul_le _ _)
    _ ≤ _ := by nlinarith

/-- At height at least one, the stated stability and entry assumptions give the
anisotropic local law and both profile-based and explicit averaged bounds. -/
theorem Model.local_law_init {χ : ℕ → ℝ} {C4 cχ : ℝ}
    (H : Model μ p B A Z z φ K) (E : Entries μ p Z χ C4 cχ) (hη0 : ∀ n u, 1 ≤ (z n u).im)
    (hs0 : ∀ᶠ n : ℕ in atTop, 2 * χ n ≤ (n : ℝ) ^ (-cχ))
    {τ c δ₀ Cm : ℝ} (hδ₀ : 0 < δ₀) (hδ : 4 * δ₀ < min c (τ / 2)) (hCm : 0 ≤ Cm)
    (hη : ∀ᶠ n : ℕ in atTop, ∀ u, (n : ℝ) ^ (-1 + τ) ≤ (z n u).im)
    (hm : ∀ n u, (mdet (B n) (A n) (z n u)).im ≤ Cm)
    (hχ : ∀ᶠ n : ℕ in atTop, χ n ≤ (n : ℝ) ^ (-c))
    {L : ∀ n, U n → Finset (U n)} {g : ∀ n, U n → ℝ} {C0 Cl : ℝ}
    (hS : GStab L (AdmS z) (fun n u ω => ‖mn (B n) (A n) (z n u) (Z n ω) - mdet (B n) (A n) (z n u)‖)
      (fun n w ω => ‖Resid (B n) (A n) (mn (B n) (A n) (z n w) (Z n ω)) (z n w)‖) g C0)
    (hC0 : 0 ≤ C0) (hL : ∀ᶠ n : ℕ in atTop, ∀ u, ((L n u).card : ℝ) ≤ (n : ℝ) ^ Cl)
    (hg : ∀ n u, 0 ≤ g n u) {cm : ℝ} (hcm : 0 < cm)
    (him : ∀ n u, cm * (z n u).im ≤ (mdet (B n) (A n) (z n u)).im)
    (hmono : ∀ n w w', (z n w).re = (z n w').re → (z n w).im ≤ (z n w').im →
      (mdet (B n) (A n) (z n w')).im / (z n w').im ≤ (mdet (B n) (A n) (z n w)).im / (z n w).im)
    {Cg : ℝ} (hCg : 0 ≤ Cg) (hmg : ∀ n u, (mdet (B n) (A n) (z n u)).im ≤ Cg * g n u) :
    SDom μ (fun n u ω => ‖mn (B n) (A n) (z n u) (Z n ω) - mdet (B n) (A n) (z n u)‖)
        (fun n u _ =>
          PhiT z (fun n u => (mdet (B n) (A n) (z n u)).im)
              (fun n u => χ n + PsiT z (fun n u => (mdet (B n) (A n) (z n u)).im) n u) χ n u ^ 2 /
            (g n u + PhiT z (fun n u => (mdet (B n) (A n) (z n u)).im)
              (fun n u => χ n + PsiT z (fun n u => (mdet (B n) (A n) (z n u)).im) n u) χ n u)) ∧
      SDom μ (fun n u ω => ‖mn (B n) (A n) (z n u) (Z n ω) - mdet (B n) (A n) (z n u)‖)
        (fun n u _ => χ n ^ 2 / (g n u + χ n) + ((n : ℝ) * (z n u).im)⁻¹) ∧
      ODomMat μ (fun n u ω => Jmat (B n) (A n) (z n u) (Z n ω) -
          Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u)))
        (fun n u _ => χ n + PsiT z (fun n u => (mdet (B n) (A n) (z n u)).im) n u) := by
  set im_m : ∀ n, U n → ℝ := fun n u => (mdet (B n) (A n) (z n u)).im
  have S := H.standing (μ := μ)
  have hK : 0 < K := by linarith [H.one_le]
  have hτ : 0 < τ := by have := min_le_right c (τ / 2); linarith
  have hc₂ : 0 < min c (τ / 2) - 4 * δ₀ := by linarith
  have hχ0 : ∀ n, 0 ≤ χ n := E.χ_nonneg
  have hm0 : ∀ n u, 0 ≤ im_m n u := fun n u => (S.im_m_pos n u).le
  have H1 := H.withPhi (φ' := fun _ _ => 1) (fun _ _ => zero_le_one) (H.close_one hη0)
  have hη1 : ∀ᶠ n : ℕ in atTop, ∀ u, (n : ℝ)⁻¹ ≤ (z n u).im := by
    filter_upwards [eventually_one_le_natCast] with n hn u
    exact (inv_le_one_of_one_le₀ hn).trans (hη0 n u)
  have hρ := rho2_le_one_of z im_m (fun _ _ => 1) hτ hCm hη hm
    (Eventually.of_forall fun _ _ => le_rfl)
  have hs : ∀ᶠ n : ℕ in atTop, ∀ u : U n, (1 + 1) * χ n ≤ (n : ℝ) ^ (-cχ) := by
    filter_upwards [hs0] with n h u; linarith
  -- `Φ_1 ≤ n^{-c₂}`
  have hχ' : ∀ᶠ n : ℕ in atTop, 0 ≤ χ n ∧ χ n ≤ (n : ℝ) ^ (-c) := by
    filter_upwards [hχ] with n h using ⟨hχ0 n, h⟩
  have hone : ∀ᶠ n : ℕ in atTop, ∀ u : U n, (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ (n : ℝ) ^ δ₀ := by
    filter_upwards [eventually_one_le_natCast] with n hn u
    exact ⟨zero_le_one, Real.one_le_rpow hn hδ₀.le⟩
  have hΦ1 := Phi_le_of_domain z im_m (fun _ _ => 1) χ hδ₀ hCm hη
    (fun n u => ⟨hm0 n u, hm n u⟩) hχ' hone
  have hmo : ∀ n w w', (z n w).re = (z n w').re → (z n w).im ≤ (z n w').im →
      im_m n w' / (z n w').im ≤ im_m n w / (z n w).im ∧
        (fun _ _ => (1 : ℝ)) n w' ≤ (fun _ _ => (1 : ℝ)) n w :=
    fun n w w' hre hle => ⟨hmono n w w' hre hle, le_rfl⟩
  have hAdm := adm_PhiT z im_m (fun _ _ => 1) χ hcm hc₂ him H.im_z (fun _ _ => zero_le_one)
    hχ0 hmo hΦ1
  have hΦ0 : ∀ n u, 0 ≤ PhiT z im_m (fun _ _ => 1) χ n u :=
    fun n u => PhiT_nonneg z im_m _ χ n u zero_le_one (hχ0 n)
  have hR := H.residual_init E hη0 hs0 hδ₀ hδ hCm hη hm hχ
  have hD := hR.mono_left (ξ' := fun n w ω =>
    ‖Resid (B n) (A n) (mn (B n) (A n) (z n w) (Z n ω)) (z n w)‖)
    fun n w ω => le_add_of_nonneg_right (norm_nonneg _)
  have hRq := hR.mono_left (ξ' := fun n w ω =>
    ‖phi (A n) (mn (B n) (A n) (z n w) (Z n ω)) - qn (B n) (A n) (z n w) (Z n ω)‖)
    fun n w ω => le_add_of_nonneg_left (norm_nonneg _)
  have hφ1 : ∀ᶠ n : ℕ in atTop, ∀ u : U n, (fun _ _ => (1 : ℝ)) n u ≤ 1 :=
    Eventually.of_forall fun _ _ => le_rfl
  have hUps := H1.ups_term E hρ hs hη1
  have hJ1 := H1.j_term (fun n => P1) (fun n => norm_P1_le) hφ1
  have hJ2 := H1.j_term (fun n => P2) (fun n => norm_P2_le) hφ1
  have hJb := SDom.of_const_mul 2 (fun _ _ _ => zero_le_one)
    ((hJ1.add hJ2).mono_right fun _ _ _ => le_of_eq (by norm_num))
  obtain ⟨-, -, h3⟩ := self_improving_abstract (V := Ux U p) hS hC0 hL hg hΦ0 hAdm hD hRq
    (a := 1 / (2 * K ^ 2)) (CL := 2 * K ^ 4) (by positivity) (by positivity)
    (fun n u ω hb => H.qn_le u ω hb) hc₂ hΦ1 (fun n v => v.1) (H.dyson_iii_le) hUps hJb
    (fun n v ω => add_nonneg (norm_nonneg _) (norm_nonneg _))
  -- Improve the initial small anisotropic error.
  have hc := (odom_of_ball h3).mono_right_ev (ζ' := fun n w _ =>
      (n : ℝ) ^ (-(min c (τ / 2) - 4 * δ₀)) * (√(∑ a, w.2.1 a ^ 2) * √(∑ a, w.2.2 a ^ 2))) (by
    filter_upwards [hΦ1] with n h w _
    exact mul_le_mul_of_nonneg_right (h w.1) (by positivity))
  have H2 := H.withPhi (φ' := fun n _ => (n : ℝ) ^ (-(min c (τ / 2) - 4 * δ₀)))
    (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _) hc
  exact H2.local_law_strong E hc₂ hs0 hη1 hδ₀ hδ hCm hη hm hχ hS hC0 hL hg hcm him hmono hCg hmg

end Step2

end AnisotropicLocalLaws
