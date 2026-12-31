import AnisotropicLocalLaws.Fluctuation.AnisotropicSums

/-! # Site bounds for anisotropic derivatives

`xK_eq` and `xKx_eq` express the fluctuation coefficient using the resolvent and block traces.
`energy_xK_le` bounds its row energy.
`dYU_two` bounds the second entry derivative by site-coordinate factors and a correction.
The final stochastic estimate bounds the first-derivative correction.
-/

open MeasureTheory Filter Finset ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section Det
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ} {z : ℂ}

/-- `x K` through `J` only. -/
theorem xK_eq (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (M : Matrix n p ℝ) (x : Idx p n → ℂ) :
    x ᵥ* Kmat B A z M = x ᵥ* (L0 B A z * Jmat B A z M) - ninv n •
      (Matrix.trace (P2 * Jmat B A z M) • (x ᵥ* (P1 * Jmat B A z M)) +
        Matrix.trace (P1 * Jmat B A z M) • (x ᵥ* (P2 * Jmat B A z M)) +
        x ᵥ* (P1 * Jmat B A z M * P2 * Jmat B A z M) +
        x ᵥ* (P2 * Jmat B A z M * P1 * Jmat B A z M)) := by
  rw [Kmat, Matrix.sub_mul, Gam_eq_proj, J_symm hB hA hz]
  simp only [Matrix.smul_mul, Matrix.add_mul, Matrix.vecMul_sub, Matrix.vecMul_smul,
    Matrix.vecMul_add]

/-- `x ⬝ K x'` through `J` only. -/
theorem xKx_eq (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (M : Matrix n p ℝ)
    (x x' : Idx p n → ℂ) :
    x ⬝ᵥ (Kmat B A z M *ᵥ x') = x ⬝ᵥ ((L0 B A z * Jmat B A z M) *ᵥ x') - ninv n *
      (Matrix.trace (P2 * Jmat B A z M) * x ⬝ᵥ ((P1 * Jmat B A z M) *ᵥ x') +
        Matrix.trace (P1 * Jmat B A z M) * x ⬝ᵥ ((P2 * Jmat B A z M) *ᵥ x') +
        x ⬝ᵥ ((P1 * Jmat B A z M * P2 * Jmat B A z M) *ᵥ x') +
        x ⬝ᵥ ((P2 * Jmat B A z M * P1 * Jmat B A z M) *ᵥ x')) := by
  rw [Kmat_eq B A z hB hA hz, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
    U_form_eq hB hA hz]
  ring

omit [DecidableEq p] [DecidableEq n] in
theorem energy_four (a b c d : Idx p n → ℂ) : vectorEnergy (a + b + c + d) ≤
    8 * (vectorEnergy a + vectorEnergy b + vectorEnergy c + vectorEnergy d) := by
  have h1 := vectorEnergy_add_le (a + b + c) d
  have h2 := vectorEnergy_add_le (a + b) c
  have h3 := vectorEnergy_add_le a b
  have := vectorEnergy_nonneg a
  have := vectorEnergy_nonneg b
  have := vectorEnergy_nonneg c
  have := vectorEnergy_nonneg d
  linarith

theorem energy_xK_le (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (M : Matrix n p ℝ)
    (x : Idx p n → ℂ) : vectorEnergy (x ᵥ* Kmat B A z M) ≤
      2 * vectorEnergy (x ᵥ* (L0 B A z * Jmat B A z M)) + 16 * (‖ninv n‖ ^ 2 *
        (‖Matrix.trace (P2 * Jmat B A z M)‖ ^ 2 * vectorEnergy (x ᵥ* (P1 * Jmat B A z M)) +
          ‖Matrix.trace (P1 * Jmat B A z M)‖ ^ 2 * vectorEnergy (x ᵥ* (P2 * Jmat B A z M)) +
          vectorEnergy (x ᵥ* (P1 * Jmat B A z M * P2 * Jmat B A z M)) +
          vectorEnergy (x ᵥ* (P2 * Jmat B A z M * P1 * Jmat B A z M)))) := by
  rw [xK_eq hB hA hz]
  refine (vectorEnergy_sub_le _ _).trans ?_
  rw [vectorEnergy_smul]
  have h := energy_four (Matrix.trace (P2 * Jmat B A z M) • (x ᵥ* (P1 * Jmat B A z M)))
    (Matrix.trace (P1 * Jmat B A z M) • (x ᵥ* (P2 * Jmat B A z M)))
    (x ᵥ* (P1 * Jmat B A z M * P2 * Jmat B A z M)) (x ᵥ* (P2 * Jmat B A z M * P1 * Jmat B A z M))
  rw [vectorEnergy_smul, vectorEnergy_smul] at h
  have hn := sq_nonneg ‖ninv n‖
  nlinarith [mul_le_mul_of_nonneg_left h hn]

end Det

section Fam
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {U : ℕ → Type*} {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {z : ∀ n, U n → ℂ} {PiD : ∀ n, U n → Matrix (Ix p n) (Ix p n) ℂ}
  {im_m φ : ∀ n, U n → ℝ} {K : ℝ} {χ : ℕ → ℝ} {C4 cχ KL : ℝ}

section Defs
variable (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ) (A : ∀ n, Matrix (Fin n) (Fin n) ℝ)
  (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ) (z : ∀ n, U n → ℂ)

/-- The norm of the entry derivative of order `r` of the anisotropic coefficient
at the current entry value. -/
noncomputable def dAU (n : ℕ) (v : Ux U p n) (s : Sx p n) (r : ℕ) (ω : Ω n) : ℝ :=
  ‖iteratedDeriv r (aU B A z Z n v s ω) (Z n ω s.1 s.2)‖
noncomputable def dYU (n : ℕ) (v : Ux U p n) (s : Sx p n) (l : ℕ) (ω : Ω n) : ℝ :=
  ‖iteratedDeriv l (yU B A z Z n v s ω) (Z n ω s.1 s.2)‖

/-- The random vector `J y` at the selected spectral parameter. -/
noncomputable def YU (n : ℕ) (v : Ux U p n) (ω : Ω n) : Ix p n → ℂ :=
  Jmat (B n) (A n) (z n v.1) (Z n ω) *ᵥ v.2.2.1
noncomputable def KU (n : ℕ) (v : Ux U p n) (ω : Ω n) : Ix p n → ℂ :=
  v.2.1.1 ᵥ* Kmat (B n) (A n) (z n v.1) (Z n ω)

end Defs

theorem dAU_le (S : Standing μ p B A Z z PiD im_m φ K) (n : ℕ) (v : Ux U p n) (s : Sx p n)
    (r : ℕ) (ω : Ω n) : dAU B A Z z n v s r ω ≤ 2 * (r.factorial *
      (2 * beta2 (Jmat (B n) (A n) (z n v.1) (Z n ω)) s.1 s.2) ^ r *
        (lsum v.2.1.1 s.1 s.2 * lsum (YU B A Z z n v ω) s.1 s.2)) :=
  w_deriv_le (S.symm_B n) (S.symm_A n) (S.im_z n v.1) (Z n ω) s.1 s.2 v.2.1.1 v.2.2.1 r

omit [∀ n, MeasurableSpace (Ω n)] in
theorem dAU_zero (n : ℕ) (v : Ux U p n) (s : Sx p n) (ω : Ω n) :
    dAU B A Z z n v s 0 ω ≤ sV v.2.1.1 (YU B A Z z n v ω) s.1 s.2 := by
  unfold dAU
  rw [iteratedDeriv_zero]
  simp only [aU, HAU, replaceRealEntry_original]
  rw [w_eq]
  exact dpair_le_sV _ _ _ _

theorem dYU_one (S : Standing μ p B A Z z PiD im_m φ K) (n : ℕ) (v : Ux U p n) (s : Sx p n)
    (ω : Ω n) : dYU B A Z z n v s 1 ω ≤ sV (KU B A Z z n v ω) (YU B A Z z n v ω) s.1 s.2 +
      Ebd (Jmat (B n) (A n) (z n v.1) (Z n ω)) v.2.1.1 v.2.2.1 s.1 s.2 := by
  unfold dYU
  have h := U_deriv_one (S.symm_B n) (S.symm_A n) (S.im_z n v.1) (Z n ω) s.1 s.2 v.2.1.1 v.2.2.1
  change ‖iteratedDeriv 1 (fun t => v.2.1.1 ⬝ᵥ (Upso (B n) (A n) (z n v.1)
    (replaceRealEntry (Z n ω) s.1 s.2 t) *ᵥ v.2.2.1)) (Z n ω s.1 s.2)‖ ≤ _
  rw [h]
  exact (norm_sub_le _ _).trans (add_le_add (dpair_le_sV _ _ _ _)
    (E_le _ _ _ _ _ (J_symm (S.symm_B n) (S.symm_A n) (S.im_z n v.1) (Z n ω))))

theorem dYU_two (S : Standing μ p B A Z z PiD im_m φ K) (n : ℕ) (v : Ux U p n) (s : Sx p n)
    (ω : Ω n) : dYU B A Z z n v s 2 ω ≤ 2 * (lsum (KU B A Z z n v ω) s.1 s.2 *
      (2 * (nlab (Jmat (B n) (A n) (z n v.1) (Z n ω)) s.1 s.2 * lsum (YU B A Z z n v ω) s.1 s.2))) +
      Rbd (Jmat (B n) (A n) (z n v.1) (Z n ω)) v.2.1.1 v.2.2.1 s.1 s.2 := by
  unfold dYU
  have hJ := J_symm (S.symm_B n) (S.symm_A n) (S.im_z n v.1) (Z n ω)
  have h := U_deriv_two (S.symm_B n) (S.symm_A n) (S.im_z n v.1) (Z n ω) s.1 s.2 v.2.1.1 v.2.2.1
  change ‖iteratedDeriv 2 (fun t => v.2.1.1 ⬝ᵥ (Upso (B n) (A n) (z n v.1)
    (replaceRealEntry (Z n ω) s.1 s.2 t) *ᵥ v.2.2.1)) (Z n ω s.1 s.2)‖ ≤ _
  rw [h]
  set J := Jmat (B n) (A n) (z n v.1) (Z n ω)
  set Kq := Kmat (B n) (A n) (z n v.1) (Z n ω)
  have e : v.2.1.1 ⬝ᵥ (((-2 : ℂ) • (Kq * Dmat s.1 s.2 * J * Dmat s.1 s.2 * J) +
      (2 : ℂ) • (Gam (J * Dmat s.1 s.2 * J) * J * Dmat s.1 s.2 * J) +
      (2 : ℂ) • (Gam (J * Dmat s.1 s.2 * J * Dmat s.1 s.2 * J) * J)) *ᵥ v.2.2.1) =
      -((2 : ℂ) * dpair (v.2.1.1 ᵥ* Kq) ((J * Dmat s.1 s.2 * J) *ᵥ v.2.2.1) s.1 s.2) +
      ((2 : ℂ) * v.2.1.1 ⬝ᵥ ((Gam (J * Dmat s.1 s.2 * J) * J * Dmat s.1 s.2 * J) *ᵥ v.2.2.1) +
        (2 : ℂ) * v.2.1.1 ⬝ᵥ ((Gam (J * Dmat s.1 s.2 * J * Dmat s.1 s.2 * J) * J) *ᵥ v.2.2.1)) := by
    rw [← form_dpair]
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul, Matrix.mul_assoc]
    ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ (Gam_terms_le _ _ _ _ _ hJ))
  rw [norm_neg, norm_mul, show ‖(2 : ℂ)‖ = 2 by simp]
  refine mul_le_mul_of_nonneg_left ((dpair_le _ _ _ _).trans (mul_le_mul_of_nonneg_left
    (lsum_MDN_le J J v.2.2.1 s.1 s.2) (lsum_nonneg _ _ _))) zero_le_two

variable [∀ n, IsProbabilityMeasure (μ n)]

/-! ### Sizes at a site -/

theorem QAss.Ebd_dom (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) :
    SDom μ (U := Vu U p) (fun n u ω => Ebd (Jmat (B n) (A n) (z n u.1.1) (Z n ω)) u.1.2.1.1
      u.1.2.2.1 u.2.1 u.2.2) (fun n u _ => (1 + φ n u.1.1) * rho2 z im_m φ n u.1.1) := by
  have S := H.std
  have hφ : ∀ n (u : Vu U p n) (ω : Ω n), 0 ≤ 1 + φ n u.1.1 := fun n u _ => by
    linarith [S.phi_nonneg n u.1.1]
  have hr : ∀ n (u : Vu U p n) (ω : Ω n), 0 ≤ nrho z im_m φ n u.1.1 := fun n u _ =>
    (S.nrho_pos n u.1.1).le
  have n2 := H.nlab_JGJ (fun n _ => P2B n)
  have n1 := H.nlab_JGJ (fun n _ => P1B n)
  have f1 := H.form_xGJy (W := Vu U p) (fun n u => u.1.1) (fun n u => u.1.2.1) (fun n u => u.1.2.2)
    (fun n _ => P1B n)
  have f2 := H.form_xGJy (W := Vu U p) (fun n u => u.1.1) (fun n u => u.1.2.1) (fun n u => u.1.2.2)
    (fun n _ => P2B n)
  have a1 := H.lsum_xGJ (fun n _ => P1B n)
  have a2 := H.lsum_xGJ (fun n _ => P2B n)
  have c2 := H.lsum_JGJy (fun n _ => P2B n)
  have c1 := H.lsum_JGJy (fun n _ => P1B n)
  have t := (((SDom.mul (fun _ _ _ => norm_nonneg _) hr n2 f1).add
    (SDom.mul (fun _ _ _ => norm_nonneg _) hr n1 f2)).add
    (SDom.mul (fun _ _ _ => lsum_nonneg _ _ _) hφ a1 c2)).add
    (SDom.mul (fun _ _ _ => lsum_nonneg _ _ _) hφ a2 c1)
  have t2 := t.det_mul (fun n _ => ‖ninv (Fin n)‖) (fun _ _ => norm_nonneg _)
  refine SDom.of_const_mul 4 (fun n u ω => mul_nonneg (hφ n u ω) (S.rho2_nonneg n u.1.1))
    ((t2.mono_left fun n u ω => le_of_eq ?_).mono_right_ev ?_)
  · simp only [Ebd, P1B, P2B]
  · filter_upwards [eventually_natCast_pos] with n hn u ω
    have e := ninv_nrho S hn u.1.1
    have h1 := hφ n u ω
    have h2 := hr n u ω
    refine le_of_eq ?_
    calc ‖ninv (Fin n)‖ * (nrho z im_m φ n u.1.1 * (1 + φ n u.1.1) +
          nrho z im_m φ n u.1.1 * (1 + φ n u.1.1) + (1 + φ n u.1.1) * nrho z im_m φ n u.1.1 +
          (1 + φ n u.1.1) * nrho z im_m φ n u.1.1)
        = 4 * ((1 + φ n u.1.1) * (‖ninv (Fin n)‖ * nrho z im_m φ n u.1.1)) := by ring
      _ = _ := by rw [e]

end Fam

end AnisotropicLocalLaws
