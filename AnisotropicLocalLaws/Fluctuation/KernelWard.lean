import AnisotropicLocalLaws.Fluctuation.AnisotropicSites

/-! # Ward bounds for the fluctuation coefficient

`QAss.Rbd_dom` bounds the correction terms in the second derivative.
`QAss.trace_dom` bounds normalized traces with a deterministic test matrix.
`QAss.EK_dom` bounds the row energy of `K`, and `QAss.Kent_dom` bounds its bilinear forms
by `(1 + φ)²` on deterministic vectors in the unit ball.
-/

open MeasureTheory Filter Finset ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section Fam
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {U : ℕ → Type*} {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {z : ∀ n, U n → ℂ} {PiD : ∀ n, U n → Matrix (Ix p n) (Ix p n) ℂ}
  {im_m φ : ∀ n, U n → ℝ} {K : ℝ} {χ : ℕ → ℝ} {C4 cχ KL : ℝ}

variable [∀ n, IsProbabilityMeasure (μ n)]

theorem QAss.Rbd_dom (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) :
    SDom μ (U := Vu U p) (fun n u ω => Rbd (Jmat (B n) (A n) (z n u.1.1) (Z n ω)) u.1.2.1.1
      u.1.2.2.1 u.2.1 u.2.2) (fun n u _ => (1 + φ n u.1.1) ^ 2 * rho2 z im_m φ n u.1.1) := by
  have S := H.std
  have hφ : ∀ n (u : Vu U p n) (ω : Ω n), 0 ≤ 1 + φ n u.1.1 := fun n u _ => by
    linarith [S.phi_nonneg n u.1.1]
  have hr : ∀ n (u : Vu U p n) (ω : Ω n), 0 ≤ nrho z im_m φ n u.1.1 := fun n u _ =>
    (S.nrho_pos n u.1.1).le
  have hφφ : ∀ n (u : Vu U p n) (ω : Ω n), 0 ≤ (1 + φ n u.1.1) * (1 + φ n u.1.1) := fun n u ω =>
    mul_nonneg (hφ n u ω) (hφ n u ω)
  have nJ := H.nlab_J
  have n2 := H.nlab_JGJ (fun n _ => P2B n)
  have n1 := H.nlab_JGJ (fun n _ => P1B n)
  have f1 := H.form_xGJy (W := Vu U p) (fun n u => u.1.1) (fun n u => u.1.2.1) (fun n u => u.1.2.2)
    (fun n _ => P1B n)
  have f2 := H.form_xGJy (W := Vu U p) (fun n u => u.1.1) (fun n u => u.1.2.1) (fun n u => u.1.2.2)
    (fun n _ => P2B n)
  have a1 := H.lsum_xGJ (fun n _ => P1B n)
  have a2 := H.lsum_xGJ (fun n _ => P2B n)
  have lY := H.lsum_Jy
  have c2 := H.lsum_JGJy (fun n _ => P2B n)
  have c1 := H.lsum_JGJy (fun n _ => P1B n)
  have L := fun n (u : Vu U p n) ω => lsum_nonneg
    (Jmat (B n) (A n) (z n u.1.1) (Z n ω) *ᵥ u.1.2.2.1) u.2.1 u.2.2
  -- the eight products, each `≺ (1+φ)² nϱ²` up to a constant
  have u1 := SDom.mul (fun _ _ _ => mul_nonneg (lsum_nonneg _ _ _) (lsum_nonneg _ _ _)) hr n2
    (SDom.mul (fun n u ω => L n u ω) hφ a1 lY)
  have u2 := SDom.mul (fun _ _ _ => mul_nonneg (lsum_nonneg _ _ _) (lsum_nonneg _ _ _)) hr n1
    (SDom.mul (fun n u ω => L n u ω) hφ a2 lY)
  have u3 := SDom.mul (fun _ _ _ => mul_nonneg zero_le_two (mul_nonneg (nlab_nonneg _ _ _)
    (lsum_nonneg _ _ _))) hφ a1 ((SDom.mul (fun n u ω => L n u ω) hr n2 lY).det_mul
      (fun _ _ => 2) (fun _ _ => zero_le_two))
  have u4 := SDom.mul (fun _ _ _ => mul_nonneg zero_le_two (mul_nonneg (nlab_nonneg _ _ _)
    (lsum_nonneg _ _ _))) hφ a2 ((SDom.mul (fun n u ω => L n u ω) hr n1 lY).det_mul
      (fun _ _ => 2) (fun _ _ => zero_le_two))
  have u5 := (SDom.mul (fun _ _ _ => norm_nonneg _) (fun n u ω => mul_nonneg (hr n u ω) (hφ n u ω))
    (SDom.mul (fun _ _ _ => nlab_nonneg _ _ _) hr n2 nJ) f1).det_mul (fun _ _ => 2)
      (fun _ _ => zero_le_two)
  have u6 := (SDom.mul (fun _ _ _ => norm_nonneg _) (fun n u ω => mul_nonneg (hr n u ω) (hφ n u ω))
    (SDom.mul (fun _ _ _ => nlab_nonneg _ _ _) hr n1 nJ) f2).det_mul (fun _ _ => 2)
      (fun _ _ => zero_le_two)
  have u7 := SDom.mul (fun _ _ _ => mul_nonneg zero_le_two (mul_nonneg (nlab_nonneg _ _ _)
    (lsum_nonneg _ _ _))) hφ a1 ((SDom.mul (fun _ _ _ => lsum_nonneg _ _ _) hφ nJ c2).det_mul
      (fun _ _ => 2) (fun _ _ => zero_le_two))
  have u8 := SDom.mul (fun _ _ _ => mul_nonneg zero_le_two (mul_nonneg (nlab_nonneg _ _ _)
    (lsum_nonneg _ _ _))) hφ a2 ((SDom.mul (fun _ _ _ => lsum_nonneg _ _ _) hφ nJ c1).det_mul
      (fun _ _ => 2) (fun _ _ => zero_le_two))
  have t := ((((u1.add u2).add u3).add u4).add (((u5.add u6).add u7).add u8)).det_mul
    (fun n _ => 2 * ‖ninv (Fin n)‖) (fun _ _ => by positivity)
  refine SDom.of_const_mul 28 (fun n u ω => mul_nonneg (pow_nonneg (hφ n u ω) 2)
    (S.rho2_nonneg n u.1.1)) ((t.mono_left fun n u ω => le_of_eq ?_).mono_right_ev ?_)
  · simp only [Rbd, P1B, P2B]
    ring
  · filter_upwards [eventually_natCast_pos] with n hn u ω
    have e := ninv_nrho S hn u.1.1
    refine le_of_eq ?_
    have e2 : ∀ a : ℝ, 2 * ‖ninv (Fin n)‖ * (a * nrho z im_m φ n u.1.1) =
        2 * a * rho2 z im_m φ n u.1.1 := fun a => by rw [← e]; ring
    calc 2 * ‖ninv (Fin n)‖ * (nrho z im_m φ n u.1.1 * ((1 + φ n u.1.1) * (1 + φ n u.1.1)) +
          nrho z im_m φ n u.1.1 * ((1 + φ n u.1.1) * (1 + φ n u.1.1)) +
          (1 + φ n u.1.1) * (2 * (nrho z im_m φ n u.1.1 * (1 + φ n u.1.1))) +
          (1 + φ n u.1.1) * (2 * (nrho z im_m φ n u.1.1 * (1 + φ n u.1.1))) +
          (2 * (nrho z im_m φ n u.1.1 * (1 + φ n u.1.1) * (1 + φ n u.1.1)) +
            2 * (nrho z im_m φ n u.1.1 * (1 + φ n u.1.1) * (1 + φ n u.1.1)) +
            (1 + φ n u.1.1) * (2 * ((1 + φ n u.1.1) * nrho z im_m φ n u.1.1)) +
            (1 + φ n u.1.1) * (2 * ((1 + φ n u.1.1) * nrho z im_m φ n u.1.1))))
        = 2 * ‖ninv (Fin n)‖ * (14 * (1 + φ n u.1.1) ^ 2 * nrho z im_m φ n u.1.1) := by ring
      _ = 2 * (14 * (1 + φ n u.1.1) ^ 2) * rho2 z im_m φ n u.1.1 := e2 _
      _ = _ := by ring

/-- `n⁻¹ |Tr(G J)| ≺ (K+2)(1+φ)`, for any index. -/
theorem QAss.trace_dom (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) {W : ℕ → Type*}
    (uu : ∀ n, W n → U n) (G : ∀ n, W n → MBall p n) :
    SDom μ (fun n w ω => ‖ninv (Fin n)‖ * ‖Matrix.trace ((G n w).1 *
      Jmat (B n) (A n) (z n (uu n w)) (Z n ω))‖) (fun n w _ => (K + 2) * (1 + φ n (uu n w))) := by
  have S := H.std
  have hφ : ∀ n (w : W n), 0 ≤ 1 + φ n (uu n w) := fun n w => by
    linarith [S.phi_nonneg n (uu n w)]
  have h1 := H.ent_gen (W := fun n => W n × Ix p n) (fun n (w : W n × Ix p n) => uu n w.1)
    (fun n (w : W n × Ix p n) => Standing.eB w.2) (fun n (w : W n × Ix p n) => Standing.eB w.2)
    (fun n (w : W n × Ix p n) => G n w.1) (fun n (_ : W n × Ix p n) => oneB n)
  have h2 := SDom.sum (ξ := fun n (w : W n) (c : Ix p n) ω => ‖(Standing.eB c).1 ⬝ᵥ (((G n w).1 *
      Jmat (B n) (A n) (z n (uu n w)) (Z n ω) * (oneB n).1) *ᵥ (Standing.eB c).1)‖)
    (ζ := fun n w _ _ => 1 + φ n (uu n w)) 2 (card_ix S) h1
  have h3 := h2.det_mul (fun n _ => ‖ninv (Fin n)‖) (fun _ _ => norm_nonneg _)
  refine (h3.mono_left fun n w ω => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).mono_right
    fun n w ω => ?_
  · rw [Matrix.trace]
    refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun c _ => ?_))
    simp only [Standing.eB, oneB, Matrix.mul_one, Matrix.diag_apply]
    rw [← entry_form]
  · simp only [sum_const, card_univ, nsmul_eq_mul]
    rw [ninv_norm, Fintype.card_fin, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (hφ n w)
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0; simp only [Nat.cast_zero, inv_zero, zero_mul]; linarith [S.one_le]
    · have hn : (0 : ℝ) < n := by exact_mod_cast hpos
      rw [inv_mul_le_iff₀ hn]
      linarith [card_ix_le S n]

/-- `∑_a |(J y)_a|² ≺ nϱ²`. -/
theorem QAss.EY_dom (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) :
    SDom μ (U := Ux U p) (fun n v ω => vectorEnergy (YU B A Z z n v ω))
      (fun n v _ => nrho z im_m φ n v.1) :=
  H.std.ward_type_core.comap fun n (v : Ux U p n) => (v.1, v.2.2)

/-- Rows `x M` with `M = F₁ J F₂ J F₃`: energy `≺ (K+2) n (nϱ²)²`. -/
theorem QAss.row2_dom (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) {W : ℕ → Type*}
    (uu : ∀ n, W n → U n) (xx : ∀ n, W n → Ball p n) (F₁ F₂ F₃ : ∀ n, W n → MBall p n) :
    SDom μ (fun n w ω => vectorEnergy ((xx n w).1 ᵥ* ((F₁ n w).1 *
      Jmat (B n) (A n) (z n (uu n w)) (Z n ω) * (F₂ n w).1 *
      Jmat (B n) (A n) (z n (uu n w)) (Z n ω) * (F₃ n w).1)))
      (fun n w _ => (K + 2) * n * nrho z im_m φ n (uu n w) ^ 2) := by
  have S := H.std
  have h1 := H.prod_gen (W := fun n => W n × Ix p n) (fun n (w : W n × Ix p n) => uu n w.1)
    (fun n (w : W n × Ix p n) => xx n w.1) (fun n (w : W n × Ix p n) => Standing.eB w.2)
    (fun n (w : W n × Ix p n) => F₁ n w.1) (fun n (w : W n × Ix p n) => F₂ n w.1)
    (fun n (w : W n × Ix p n) => F₃ n w.1)
  have h2 := h1.pow (fun _ _ _ => norm_nonneg _)
    (fun n (w : W n × Ix p n) _ => (S.nrho_pos n (uu n w.1)).le) 2
  have h3 := SDom.sum (ξ := fun n (w : W n) (c : Ix p n) ω => ‖(xx n w).1 ⬝ᵥ (((F₁ n w).1 *
      Jmat (B n) (A n) (z n (uu n w)) (Z n ω) * (F₂ n w).1 *
      Jmat (B n) (A n) (z n (uu n w)) (Z n ω) * (F₃ n w).1) *ᵥ (Standing.eB c).1)‖ ^ 2)
    (ζ := fun n w _ _ => nrho z im_m φ n (uu n w) ^ 2) 2 (card_ix S) h2
  refine (h3.mono_left fun n w ω => le_of_eq ?_).mono_right fun n w ω => ?_
  · unfold vectorEnergy
    refine sum_congr rfl fun c _ => ?_
    rw [entry_right]
    rfl
  · simp only [sum_const, card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (card_ix_le S n) (sq_nonneg _)

omit [∀ n, IsProbabilityMeasure (μ n)] in
/-- `‖KL⁻¹L₀‖`-normalization: `x ᵥ* (L₀ J) = KL • (x ᵥ* ((KL⁻¹L₀) J 1))`. -/
theorem QAss.L0B_vecMul (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) (n : ℕ) (u : U n)
    (x : Ix p n → ℂ) (J : Matrix (Ix p n) (Ix p n) ℂ) :
    x ᵥ* (L0 (B n) (A n) (z n u) * J) = (KL : ℂ) • (x ᵥ* ((L0B H n u).1 * J * (oneB n).1)) := by
  have h1 : (KL : ℂ) ≠ 0 := by exact_mod_cast (by linarith [H.one_le_KL] : (0 : ℝ) < KL).ne'
  simp only [L0B, oneB, Matrix.mul_one, Matrix.smul_mul, Matrix.vecMul_smul, smul_smul,
    mul_inv_cancel₀ h1, one_smul]

omit [∀ n, IsProbabilityMeasure (μ n)] in
theorem QAss.L0B_form (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) (n : ℕ) (u : U n)
    (x y : Ix p n → ℂ) (J : Matrix (Ix p n) (Ix p n) ℂ) :
    x ⬝ᵥ ((L0 (B n) (A n) (z n u) * J) *ᵥ y) =
      (KL : ℂ) * (x ⬝ᵥ (((L0B H n u).1 * J * (oneB n).1) *ᵥ y)) := by
  have h1 : (KL : ℂ) ≠ 0 := by exact_mod_cast (by linarith [H.one_le_KL] : (0 : ℝ) < KL).ne'
  simp only [L0B, oneB, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ h1, one_mul]

/-- The row energy of `K` is stochastically dominated by `(1 + φ)² nrho`. -/
theorem QAss.EK_dom (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) :
    SDom μ (U := Ux U p) (fun n v ω => vectorEnergy (KU B A Z z n v ω))
      (fun n v _ => (1 + φ n v.1) ^ 2 * nrho z im_m φ n v.1) := by
  have S := H.std
  have hK := S.one_le
  have hKL := H.one_le_KL
  have hφ : ∀ n (v : Ux U p n) (ω : Ω n), 0 ≤ 1 + φ n v.1 := fun n v _ => by
    linarith [S.phi_nonneg n v.1]
  have hr : ∀ n (v : Ux U p n) (ω : Ω n), 0 ≤ nrho z im_m φ n v.1 := fun n v _ =>
    (S.nrho_pos n v.1).le
  have w0 := H.ward_gen (W := Ux U p) (fun n (v : Ux U p n) => v.1) (fun n (v : Ux U p n) => v.2.1)
    (fun n (v : Ux U p n) => L0B H n v.1) (fun n (_ : Ux U p n) => oneB n)
  have w1 := H.ward_gen (W := Ux U p) (fun n (v : Ux U p n) => v.1) (fun n (v : Ux U p n) => v.2.1)
    (fun n (_ : Ux U p n) => P1B n) (fun n (_ : Ux U p n) => oneB n)
  have w2 := H.ward_gen (W := Ux U p) (fun n (v : Ux U p n) => v.1) (fun n (v : Ux U p n) => v.2.1)
    (fun n (_ : Ux U p n) => P2B n) (fun n (_ : Ux U p n) => oneB n)
  have t2 := H.trace_dom (W := Ux U p) (fun n (v : Ux U p n) => v.1) (fun n (_ : Ux U p n) => P2B n)
  have t1 := H.trace_dom (W := Ux U p) (fun n (v : Ux U p n) => v.1) (fun n (_ : Ux U p n) => P1B n)
  have r1 := H.row2_dom (W := Ux U p) (fun n (v : Ux U p n) => v.1) (fun n (v : Ux U p n) => v.2.1)
    (fun n (_ : Ux U p n) => P1B n) (fun n (_ : Ux U p n) => P2B n) (fun n (_ : Ux U p n) => oneB n)
  have r2 := H.row2_dom (W := Ux U p) (fun n (v : Ux U p n) => v.1) (fun n (v : Ux U p n) => v.2.1)
    (fun n (_ : Ux U p n) => P2B n) (fun n (_ : Ux U p n) => P1B n) (fun n (_ : Ux U p n) => oneB n)
  have hT : ∀ n (v : Ux U p n) (ω : Ω n), 0 ≤ (K + 2) * (1 + φ n v.1) := fun n v ω =>
    mul_nonneg (by linarith) (hφ n v ω)
  have q2 := SDom.mul (fun _ _ _ => vectorEnergy_nonneg _) (fun n v ω => pow_nonneg (hT n v ω) 2)
    (t2.pow (fun _ _ _ => by positivity) hT 2) w1
  have q1 := SDom.mul (fun _ _ _ => vectorEnergy_nonneg _) (fun n v ω => pow_nonneg (hT n v ω) 2)
    (t1.pow (fun _ _ _ => by positivity) hT 2) w2
  have total := ((w0.det_mul (fun _ _ => 2 * KL ^ 2) (fun _ _ => by positivity)).add
    ((((q2.add q1).add (r1.det_mul (fun n _ => ‖ninv (Fin n)‖ ^ 2) (fun _ _ => by positivity))).add
      (r2.det_mul (fun n _ => ‖ninv (Fin n)‖ ^ 2) (fun _ _ => by positivity))).det_mul
        (fun _ _ => 16) (fun _ _ => by norm_num)))
  refine SDom.of_const_mul (2 * KL ^ 2 + 32 * (K + 2) ^ 2 + 32 * (K + 2))
    (fun n v ω => mul_nonneg (pow_nonneg (hφ n v ω) 2) (hr n v ω))
    ((total.mono_left fun n v ω => ?_).mono_right_ev ?_)
  · refine (energy_xK_le (S.symm_B n) (S.symm_A n) (S.im_z n v.1) (Z n ω) v.2.1.1).trans
      (le_of_eq ?_)
    rw [H.L0B_vecMul n v.1, vectorEnergy_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    simp only [P1B, P2B, oneB, Matrix.mul_one, mul_pow]
    ring
  · filter_upwards [H.rho_le, eventually_natCast_pos] with n hρ hn v ω
    have e := ninv_nrho S hn v.1
    have h1 := hφ n v ω
    have h2 := hr n v ω
    have h3 : 1 ≤ (1 + φ n v.1) ^ 2 := one_le_pow₀ (by linarith [S.phi_nonneg n v.1])
    have e2 : ‖ninv (Fin n)‖ ^ 2 * ((K + 2) * n * nrho z im_m φ n v.1 ^ 2) =
        (K + 2) * nrho z im_m φ n v.1 * rho2 z im_m φ n v.1 := by
      rw [← e, ninv_norm, Fintype.card_fin]
      have : (n : ℝ) ≠ 0 := hn.ne'
      field_simp
    rw [e2]
    have h4 : (K + 2) * nrho z im_m φ n v.1 * rho2 z im_m φ n v.1 ≤
        (K + 2) * nrho z im_m φ n v.1 * (1 + φ n v.1) ^ 2 :=
      mul_le_mul_of_nonneg_left ((hρ v.1).trans h3) (mul_nonneg (by linarith) h2)
    nlinarith [mul_le_mul_of_nonneg_left h3 (mul_nonneg (sq_nonneg KL) h2)]

/-- `|x ⬝ K x'| ≺ (1+φ)²`, for any index. -/
theorem QAss.Kent_dom (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) {W : ℕ → Type*}
    (uu : ∀ n, W n → U n) (xx xx' : ∀ n, W n → Ball p n) :
    SDom μ (fun n w ω => ‖(xx n w).1 ⬝ᵥ (Kmat (B n) (A n) (z n (uu n w)) (Z n ω) *ᵥ (xx' n w).1)‖)
      (fun n w _ => (1 + φ n (uu n w)) ^ 2) := by
  have S := H.std
  have hK := S.one_le
  have hKL := H.one_le_KL
  have hφ : ∀ n (w : W n) (ω : Ω n), 0 ≤ 1 + φ n (uu n w) := fun n w _ => by
    linarith [S.phi_nonneg n (uu n w)]
  have hT : ∀ n (w : W n) (ω : Ω n), 0 ≤ (K + 2) * (1 + φ n (uu n w)) := fun n w ω =>
    mul_nonneg (by linarith) (hφ n w ω)
  have e0 := H.ent_gen uu xx xx' (fun n w => L0B H n (uu n w)) (fun n _ => oneB n)
  have t2 := H.trace_dom uu (fun n (_ : W n) => P2B n)
  have t1 := H.trace_dom uu (fun n (_ : W n) => P1B n)
  have f1 := H.form_xGJy uu xx xx' (fun n (_ : W n) => P1B n)
  have f2 := H.form_xGJy uu xx xx' (fun n (_ : W n) => P2B n)
  have p1 := H.prod_gen uu xx xx' (fun n (_ : W n) => P1B n) (fun n (_ : W n) => P2B n)
    (fun n (_ : W n) => oneB n)
  have p2 := H.prod_gen uu xx xx' (fun n (_ : W n) => P2B n) (fun n (_ : W n) => P1B n)
    (fun n (_ : W n) => oneB n)
  have total := (e0.det_mul (fun _ _ => KL) (fun _ _ => by linarith)).add
    ((((SDom.mul (fun _ _ _ => norm_nonneg _) hT t2 f1).add
      (SDom.mul (fun _ _ _ => norm_nonneg _) hT t1 f2)).add
      (p1.det_mul (fun n _ => ‖ninv (Fin n)‖) (fun _ _ => norm_nonneg _))).add
      (p2.det_mul (fun n _ => ‖ninv (Fin n)‖) (fun _ _ => norm_nonneg _)))
  refine SDom.of_const_mul (KL + 2 * (K + 2) + 2) (fun n w ω => pow_nonneg (hφ n w ω) 2)
    ((total.mono_left fun n w ω => ?_).mono_right_ev ?_)
  · rw [xKx_eq (S.symm_B n) (S.symm_A n) (S.im_z n (uu n w)), H.L0B_form n (uu n w)]
    refine (norm_sub_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    · rw [norm_mul]
      refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add (le_of_eq (norm_mul _ _))
          (le_of_eq (norm_mul _ _)))) le_rfl)) le_rfl)) (norm_nonneg _)).trans (le_of_eq ?_)
      simp only [P1B, P2B, oneB, Matrix.mul_one]
      ring
  · filter_upwards [H.rho_le, eventually_natCast_pos] with n hρ hn w ω
    have e := ninv_nrho S hn (uu n w)
    have h1 := hφ n w ω
    have h3 : 1 ≤ 1 + φ n (uu n w) := by linarith [S.phi_nonneg n (uu n w)]
    have h4 : 1 ≤ (1 + φ n (uu n w)) ^ 2 := one_le_pow₀ h3
    rw [e]
    have h5 := hρ (uu n w)
    have h6 : (1 + φ n (uu n w)) ≤ (1 + φ n (uu n w)) ^ 2 := by nlinarith
    have h7 := S.rho2_nonneg n (uu n w)
    nlinarith

end Fam

end AnisotropicLocalLaws
