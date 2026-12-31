import AnisotropicLocalLaws.Fluctuation.AveragedCentered

/-! # Averaged estimates for the full fluctuation

`trace_Gamo` expresses the tested off-diagonal covariance trace by site entries.
`Tv_split` separates the trace of `Υ°` into the full fluctuation and covariance correction.
`TgoT_dom` bounds that correction through Ward sums.
`Model.averaged_Ups` gives the full normalized trace bound at scale `PhiT²`.
-/

open MeasureTheory Filter Finset
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section Det
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]

omit [DecidableEq p] [DecidableEq n] in
theorem trace_Gamo (J F : Matrix (Idx p n) (Idx p n) ℂ) :
    Matrix.trace (F * Gamo J * J) = ninv n * ∑ s : n × p,
      (J (lab2 s.1) (lab1 s.2) * (J * F) (lab2 s.1) (lab1 s.2) +
        J (lab1 s.2) (lab2 s.1) * (J * F) (lab1 s.2) (lab2 s.1)) := by
  rw [Gamo, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc,
    Matrix.trace_mul_comm, Matrix.mul_assoc]
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_sum_type, transposeChannels,
    Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add, Fintype.sum_prod_type,
    Finset.sum_add_distrib, lab1, lab2]
  rw [add_comm, Finset.sum_comm]

theorem trace_Gamo_le (J F : Matrix (Idx p n) (Idx p n) ℂ) :
    ‖Matrix.trace (F * Gamo J * J)‖ ≤ (Fintype.card n : ℝ)⁻¹ * ((1 / 2) *
      (∑ s : n × p, (‖(J * (1 : Matrix (Idx p n) (Idx p n) ℂ)) (lab1 s.2) (lab2 s.1)‖ ^ 2 +
        ‖(J * (1 : Matrix (Idx p n) (Idx p n) ℂ)) (lab2 s.1) (lab1 s.2)‖ ^ 2) +
        ∑ s : n × p, (‖(J * F) (lab1 s.2) (lab2 s.1)‖ ^ 2 + ‖(J * F) (lab2 s.1) (lab1 s.2)‖ ^ 2))) := by
  rw [trace_Gamo, norm_mul, ninv_norm]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun s _ => ?_
  rw [mul_one]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  nlinarith [sq_nonneg (‖J (lab2 s.1) (lab1 s.2)‖ - ‖(J * F) (lab2 s.1) (lab1 s.2)‖),
    sq_nonneg (‖J (lab1 s.2) (lab2 s.1)‖ - ‖(J * F) (lab1 s.2) (lab2 s.1)‖)]

end Det

section Stoch
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {U : ℕ → Type*} {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {z : ∀ n, U n → ℂ} {PiD : ∀ n, U n → Matrix (Ix p n) (Ix p n) ℂ}
  {im_m φ : ∀ n, U n → ℝ} {K : ℝ} {χ : ℕ → ℝ} {C4 cχ KL : ℝ}

/-- `n⁻¹ Tr(F Υ)`. -/
noncomputable def TupsT (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (A : ∀ n, Matrix (Fin n) (Fin n) ℝ) (z : ∀ n, U n → ℂ)
    (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ) (n : ℕ) (w : Wx U p n) (ω : Ω n) : ℂ :=
  ninv (Fin n) * Matrix.trace (w.2.1 * Ups (B n) (A n) (z n w.1) (Z n ω))

/-- `n⁻¹ Tr(F Γ_o[J] J)`. -/
noncomputable def TgoT (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (A : ∀ n, Matrix (Fin n) (Fin n) ℝ) (z : ∀ n, U n → ℂ)
    (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ) (n : ℕ) (w : Wx U p n) (ω : Ω n) : ℂ :=
  ninv (Fin n) * Matrix.trace (w.2.1 * Gamo (Jmat (B n) (A n) (z n w.1) (Z n ω)) *
    Jmat (B n) (A n) (z n w.1) (Z n ω))

omit [∀ n, MeasurableSpace (Ω n)] in
/-- `n⁻¹ Tr(F Υ°) = n⁻¹ Tr(F Υ) + n⁻¹ Tr(F Γ_o[J] J)`. -/
theorem Tv_split (n : ℕ) (w : Wx U p n) (ω : Ω n) :
    Tv B A z Z n w ω = TupsT B A z Z n w ω + TgoT B A z Z n w ω := by
  simp only [Tv, HYT, Tcal, Upso, TupsT, TgoT, Ups, Gam_split, add_mul, mul_add,
    Matrix.trace_add, mul_assoc]
  ring

omit [∀ n, MeasurableSpace (Ω n)] in
theorem TgoT_le (n : ℕ) (w : Wx U p n) (ω : Ω n) :
    ‖TgoT B A z Z n w ω‖ ≤ (n : ℝ)⁻¹ ^ 2 * ((1 / 2) *
      (hsT B A Z z n (w.1, oneB n) ω + hsT B A Z z n w ω)) := by
  rw [TgoT, norm_mul, ninv_norm, Fintype.card_fin]
  have h := trace_Gamo_le (Jmat (B n) (A n) (z n w.1) (Z n ω)) w.2.1
  rw [Fintype.card_fin] at h
  calc _ ≤ (n : ℝ)⁻¹ * ((n : ℝ)⁻¹ * ((1 / 2) *
        (hsT B A Z z n (w.1, oneB n) ω + hsT B A Z z n w ω))) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ = _ := by ring

variable [∀ n, IsProbabilityMeasure (μ n)]

/-- `|n⁻¹ Tr(F Γ_o[J] J)| ≺ n⁻² · 2 (K+2) n · n ϱ²`. -/
theorem TgoT_dom (S : Standing μ p B A Z z PiD im_m φ K) :
    SDom μ (U := Wx U p) (fun n w ω => ‖TgoT B A z Z n w ω‖)
      (fun n w _ => (n : ℝ)⁻¹ ^ 2 * ((1 / 2) * (2 * ((K + 2) * n) * nrho z im_m φ n w.1 +
        2 * ((K + 2) * n) * nrho z im_m φ n w.1))) := by
  have h := (((hs_dom S).comap (V := Wx U p) fun n w => (w.1, oneB n)).add (hs_dom S)).det_mul
    (fun n _ => (n : ℝ)⁻¹ ^ 2 * (1 / 2)) fun n _ => by positivity
  refine (h.mono_left (ξ' := fun n (w : Wx U p n) ω => ‖TgoT B A z Z n w ω‖)
    fun n w ω => (TgoT_le n w ω).trans (le_of_eq (by ring))).mono_right fun n w ω => le_of_eq ?_
  ring

/-- The normalized tested full fluctuation trace is stochastically dominated
by `PhiT²`, uniformly over spectral labels and test matrices of norm at most one. -/
theorem QAss.averaged_Ups (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) :
    SDom μ (fun n (w : Wx U p n) ω => ‖TupsT B A z Z n w ω‖)
      (fun n w _ => PhiT z im_m φ χ n w.1 ^ 2) := by
  have S := H.std
  have hK := S.one_le
  have h := (H.averaged_bound.add (TgoT_dom S)).mono_left
    (ξ' := fun n (w : Wx U p n) ω => ‖TupsT B A z Z n w ω‖) fun n w ω => by
      have e : TupsT B A z Z n w ω = Tv B A z Z n w ω - TgoT B A z Z n w ω := by
        rw [Tv_split]; ring
      rw [e]
      exact norm_sub_le _ _
  refine SDom.of_const_mul (1 + 2 * (K + 2)) (fun n w _ => by unfold PhiT; positivity)
    (h.mono_right_ev ?_)
  filter_upwards [eventually_natCast_pos] with n hn w ω
  have hφ : 1 ≤ 1 + φ n w.1 := by linarith [S.phi_nonneg n w.1]
  have hr : 0 ≤ rr z im_m φ n w.1 := Real.sqrt_nonneg _
  have hχ := H.ent.χ_nonneg n
  have e : (n : ℝ)⁻¹ ^ 2 * ((1 / 2) * (2 * ((K + 2) * n) * nrho z im_m φ n w.1 +
      2 * ((K + 2) * n) * nrho z im_m φ n w.1)) = 2 * (K + 2) * rr z im_m φ n w.1 ^ 2 := by
    rw [nrho_eq S hn w.1]
    unfold rr
    field_simp
    ring
  have hP : rr z im_m φ n w.1 ^ 2 ≤ PhiT z im_m φ χ n w.1 ^ 2 := by
    unfold PhiT
    refine pow_le_pow_left₀ hr ?_ 2
    calc rr z im_m φ n w.1 ≤ 1 * (χ n + rr z im_m φ n w.1) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (one_le_pow₀ hφ) (by positivity)
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left hP (by linarith : (0 : ℝ) ≤ 2 * (K + 2))]

/-- For a model with truncated entries, the normalized tested full
fluctuation trace has scale `PhiT²` under the stated eventual bounds
on `rho2`, the support scale, and the spectral height. -/
theorem Model.averaged_Ups (H : Model μ p B A Z z φ K) (E : Entries μ p Z χ C4 cχ)
    (hρ : ∀ᶠ n : ℕ in atTop, ∀ u,
      rho2 z (fun n u => (mdet (B n) (A n) (z n u)).im) φ n u ≤ 1)
    (hs : ∀ᶠ n : ℕ in atTop, ∀ u, (1 + φ n u) * χ n ≤ (n : ℝ) ^ (-cχ))
    (hη : ∀ᶠ n : ℕ in atTop, ∀ u, (n : ℝ)⁻¹ ≤ (z n u).im) :
    SDom μ (fun n (w : Wx U p n) ω => ‖TupsT B A z Z n w ω‖)
      (fun n w _ => PhiT z (fun n u => (mdet (B n) (A n) (z n u)).im) φ χ n w.1 ^ 2) :=
  QAss.averaged_Ups (KL := 4 * K)
    { std := H.standing, ent := E, one_le_KL := by linarith [H.one_le], norm_L0 := H.norm_L0
      rho_le := hρ, small := hs, eta := hη }

end Stoch

end AnisotropicLocalLaws
