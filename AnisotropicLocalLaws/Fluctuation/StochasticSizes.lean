import AnisotropicLocalLaws.Fluctuation.FirstDerivatives

/-! # Stochastic sizes of resolvent products

`QAss.ent_gen` bounds bilinear forms of a resolvent with deterministic matrix factors.
`QAss.prod_gen` bounds products with two resolvents by size times the squared resolvent scale.
`QAss.ward_gen` gives the corresponding row-energy bound.
`QAss.nlab_J` and the other site estimates apply these bounds to the two indices of an entry.
-/

open MeasureTheory Filter Finset ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section Det
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]

omit [DecidableEq p] [DecidableEq n] in
theorem form_transpose_eq (F₁ F₂ J : Matrix (Idx p n) (Idx p n) ℂ) (x y : Idx p n → ℂ) :
    (F₁ᵀ *ᵥ x) ⬝ᵥ (J *ᵥ (F₂ *ᵥ y)) = x ⬝ᵥ ((F₁ * J * F₂) *ᵥ y) := by
  rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec]

omit [DecidableEq p] [DecidableEq n] in
theorem form3_transpose_eq (F₁ F₂ F₃ J : Matrix (Idx p n) (Idx p n) ℂ) (x y : Idx p n → ℂ) :
    (F₁ᵀ *ᵥ x) ⬝ᵥ ((J * F₂ * J) *ᵥ (F₃ *ᵥ y)) = x ⬝ᵥ ((F₁ * J * F₂ * J * F₃) *ᵥ y) := by
  rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec]
  simp only [Matrix.mul_assoc]

theorem Kmat_eq (B : Matrix p p ℝ) (A : Matrix n n ℝ) (z : ℂ) (hB : Bᵀ = B) (hA : Aᵀ = A)
    (hz : 0 < z.im) (M : Matrix n p ℝ) : Kmat B A z M = 1 - Upso B A z M := by
  rw [Upso_J_only hB hA hz, Kmat, Matrix.sub_mul]
  abel

end Det

section Fam
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {U : ℕ → Type*} {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {z : ∀ n, U n → ℂ} {PiD : ∀ n, U n → Matrix (Ix p n) (Ix p n) ℂ}
  {im_m φ : ∀ n, U n → ℝ} {K : ℝ} {χ : ℕ → ℝ} {C4 cχ KL : ℝ}

/-- The label `e_μ` (`false`) or `e_i` (`true`) of a site. -/
def labI {n : ℕ} (s : Sx p n) (b : Bool) : Ix p n := if b then lab1 s.2 else lab2 s.1

theorem nlab_eq_sum {n : ℕ} (M : Matrix (Ix p n) (Ix p n) ℂ) (s : Sx p n) :
    nlab M s.1 s.2 = ∑ c : Bool × Bool, ‖M (labI s c.1) (labI s c.2)‖ := by
  simp only [nlab, Fintype.sum_prod_type, Fintype.sum_bool, labI, ite_true, Bool.false_eq_true,
    ite_false]
  ring

theorem lsum_eq_sum {n : ℕ} (u : Ix p n → ℂ) (s : Sx p n) :
    lsum u s.1 s.2 = ∑ b : Bool, ‖u (labI s b)‖ := by
  simp only [lsum, Fintype.sum_bool, labI, ite_true, Bool.false_eq_true, ite_false]
  ring

variable [∀ n, IsProbabilityMeasure (μ n)]

/-- Entries of `F₁ J F₂`: `≺ 1+φ`. -/
theorem QAss.ent_gen (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) {W : ℕ → Type*}
    (uu : ∀ n, W n → U n) (xx yy : ∀ n, W n → Ball p n) (F₁ F₂ : ∀ n, W n → MBall p n) :
    SDom μ (fun n w ω => ‖(xx n w).1 ⬝ᵥ (((F₁ n w).1 * Jmat (B n) (A n) (z n (uu n w)) (Z n ω) *
      (F₂ n w).1) *ᵥ (yy n w).1)‖) (fun n w _ => 1 + φ n (uu n w)) := by
  refine (H.std.entry_bound.comap (V := W) fun n w => (uu n w,
    Standing.mB (Standing.tB (F₁ n w)) (xx n w), Standing.mB (F₂ n w) (yy n w))).mono_left
      fun n w ω => le_of_eq ?_
  simp only [Standing.mB, Standing.tB]
  rw [form_transpose_eq]

/-- Entries of `F₁ J F₂ J F₃`: `≺ nϱ²`. -/
theorem QAss.prod_gen (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) {W : ℕ → Type*}
    (uu : ∀ n, W n → U n) (xx yy : ∀ n, W n → Ball p n) (F₁ F₂ F₃ : ∀ n, W n → MBall p n) :
    SDom μ (fun n w ω => ‖(xx n w).1 ⬝ᵥ (((F₁ n w).1 * Jmat (B n) (A n) (z n (uu n w)) (Z n ω) *
      (F₂ n w).1 * Jmat (B n) (A n) (z n (uu n w)) (Z n ω) * (F₃ n w).1) *ᵥ (yy n w).1)‖)
      (fun n w _ => nrho z im_m φ n (uu n w)) := by
  refine (H.std.product_two.comap (V := W) fun n w => (uu n w, (false, false),
    Standing.mB (Standing.tB (F₁ n w)) (xx n w), Standing.mB (F₃ n w) (yy n w), F₂ n w)).mono_left
      fun n w ω => le_of_eq ?_
  simp only [Standing.mB, Standing.tB, Standing.Jc, Bool.false_eq_true, ite_false]
  rw [form3_transpose_eq]

/-- Rows of `F₁ J F₂`: energy `≺ nϱ²`. -/
theorem QAss.ward_gen (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) {W : ℕ → Type*}
    (uu : ∀ n, W n → U n) (xx : ∀ n, W n → Ball p n) (F₁ F₂ : ∀ n, W n → MBall p n) :
    SDom μ (fun n w ω => vectorEnergy ((xx n w).1 ᵥ* ((F₁ n w).1 *
      Jmat (B n) (A n) (z n (uu n w)) (Z n ω) * (F₂ n w).1)))
      (fun n w _ => nrho z im_m φ n (uu n w)) := by
  refine (H.std.ward_type.comap (V := W) fun n w => (uu n w, (F₁ n w, F₂ n w), xx n w)).mono_left
    fun n w ω => ?_
  unfold vectorEnergy
  exact sum_le_sum fun a _ => le_add_of_nonneg_right (sq_nonneg _)

/-! ### Sizes at the two labels of a site -/

omit [∀ n, IsProbabilityMeasure (μ n)] in
/-- `n⁻¹ nϱ² = ϱ²`. -/
theorem ninv_nrho (S : Standing μ p B A Z z PiD im_m φ K) {n : ℕ} (hn : (0 : ℝ) < n) (u : U n) :
    ‖ninv (Fin n)‖ * nrho z im_m φ n u = rho2 z im_m φ n u := by
  rw [ninv_norm, Fintype.card_fin, nrho_eq S hn, Real.sq_sqrt (S.rho2_nonneg n u)]
  field_simp

theorem QAss.nlab_J (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) :
    SDom μ (U := Vu U p) (fun n u ω => nlab (Jmat (B n) (A n) (z n u.1.1) (Z n ω)) u.2.1 u.2.2)
      (fun n u _ => 1 + φ n u.1.1) := by
  have hφ : ∀ n (u : Vu U p n) (ω : Ω n), 0 ≤ 1 + φ n u.1.1 := fun n u _ => by
    linarith [H.std.phi_nonneg n u.1.1]
  have h := H.ent_gen (W := fun n => Vu U p n × (Bool × Bool)) (fun n w => w.1.1.1)
    (fun n w => Standing.eB (labI w.1.2 w.2.1)) (fun n w => Standing.eB (labI w.1.2 w.2.2))
    (fun n _ => oneB n) (fun n _ => oneB n)
  refine (SDom.fin_sum hφ (h.mono_left fun n w ω => le_of_eq ?_)).mono_left fun n u ω =>
    le_of_eq (nlab_eq_sum _ u.2)
  simp only [Standing.eB, oneB, Matrix.one_mul, Matrix.mul_one]
  rw [← entry_form]

theorem QAss.nlab_JGJ (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) (G : ∀ n, U n → MBall p n) :
    SDom μ (U := Vu U p) (fun n u ω => nlab (Jmat (B n) (A n) (z n u.1.1) (Z n ω) * (G n u.1.1).1 *
      Jmat (B n) (A n) (z n u.1.1) (Z n ω)) u.2.1 u.2.2) (fun n u _ => nrho z im_m φ n u.1.1) := by
  have h0 : ∀ n (u : Vu U p n) (ω : Ω n), 0 ≤ nrho z im_m φ n u.1.1 := fun n u _ =>
    (H.std.nrho_pos n u.1.1).le
  have h := H.prod_gen (W := fun n => Vu U p n × (Bool × Bool)) (fun n w => w.1.1.1)
    (fun n w => Standing.eB (labI w.1.2 w.2.1)) (fun n w => Standing.eB (labI w.1.2 w.2.2))
    (fun n _ => oneB n) (fun n w => G n w.1.1.1) (fun n _ => oneB n)
  refine (SDom.fin_sum h0 (h.mono_left fun n w ω => le_of_eq ?_)).mono_left fun n u ω =>
    le_of_eq (nlab_eq_sum _ u.2)
  simp only [Standing.eB, oneB, Matrix.one_mul, Matrix.mul_one]
  rw [← entry_form]

theorem QAss.lsum_xGJ (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) (G : ∀ n, U n → MBall p n) :
    SDom μ (U := Vu U p) (fun n u ω => lsum (u.1.2.1.1 ᵥ* ((G n u.1.1).1 *
      Jmat (B n) (A n) (z n u.1.1) (Z n ω))) u.2.1 u.2.2) (fun n u _ => 1 + φ n u.1.1) := by
  have hφ : ∀ n (u : Vu U p n) (ω : Ω n), 0 ≤ 1 + φ n u.1.1 := fun n u _ => by
    linarith [H.std.phi_nonneg n u.1.1]
  have h := H.ent_gen (W := fun n => Vu U p n × Bool) (fun n w => w.1.1.1)
    (fun n w => w.1.1.2.1) (fun n w => Standing.eB (labI w.1.2 w.2))
    (fun n w => G n w.1.1.1) (fun n _ => oneB n)
  refine (SDom.fin_sum hφ (h.mono_left fun n w ω => le_of_eq ?_)).mono_left fun n u ω =>
    le_of_eq (lsum_eq_sum _ u.2)
  simp only [Standing.eB, oneB, Matrix.mul_one]
  rw [entry_right]

theorem QAss.lsum_Jy (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) :
    SDom μ (U := Vu U p) (fun n u ω => lsum (Jmat (B n) (A n) (z n u.1.1) (Z n ω) *ᵥ u.1.2.2.1)
      u.2.1 u.2.2) (fun n u _ => 1 + φ n u.1.1) := by
  have hφ : ∀ n (u : Vu U p n) (ω : Ω n), 0 ≤ 1 + φ n u.1.1 := fun n u _ => by
    linarith [H.std.phi_nonneg n u.1.1]
  have h := H.ent_gen (W := fun n => Vu U p n × Bool) (fun n w => w.1.1.1)
    (fun n w => Standing.eB (labI w.1.2 w.2)) (fun n w => w.1.1.2.2)
    (fun n _ => oneB n) (fun n _ => oneB n)
  refine (SDom.fin_sum hφ (h.mono_left fun n w ω => le_of_eq ?_)).mono_left fun n u ω =>
    le_of_eq (lsum_eq_sum _ u.2)
  simp only [Standing.eB, oneB, Matrix.one_mul, Matrix.mul_one]
  rw [entry_left]

theorem QAss.lsum_JGJy (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) (G : ∀ n, U n → MBall p n) :
    SDom μ (U := Vu U p) (fun n u ω => lsum ((Jmat (B n) (A n) (z n u.1.1) (Z n ω) * (G n u.1.1).1 *
      Jmat (B n) (A n) (z n u.1.1) (Z n ω)) *ᵥ u.1.2.2.1) u.2.1 u.2.2)
      (fun n u _ => nrho z im_m φ n u.1.1) := by
  have h0 : ∀ n (u : Vu U p n) (ω : Ω n), 0 ≤ nrho z im_m φ n u.1.1 := fun n u _ =>
    (H.std.nrho_pos n u.1.1).le
  have h := H.prod_gen (W := fun n => Vu U p n × Bool) (fun n w => w.1.1.1)
    (fun n w => Standing.eB (labI w.1.2 w.2)) (fun n w => w.1.1.2.2)
    (fun n _ => oneB n) (fun n w => G n w.1.1.1) (fun n _ => oneB n)
  refine (SDom.fin_sum h0 (h.mono_left fun n w ω => le_of_eq ?_)).mono_left fun n u ω =>
    le_of_eq (lsum_eq_sum _ u.2)
  simp only [Standing.eB, oneB, Matrix.one_mul, Matrix.mul_one]
  rw [entry_left]

theorem QAss.form_xGJy (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) {W : ℕ → Type*}
    (uu : ∀ n, W n → U n) (xx yy : ∀ n, W n → Ball p n) (G : ∀ n, W n → MBall p n) :
    SDom μ (fun n w ω => ‖(xx n w).1 ⬝ᵥ (((G n w).1 * Jmat (B n) (A n) (z n (uu n w)) (Z n ω)) *ᵥ
      (yy n w).1)‖) (fun n w _ => 1 + φ n (uu n w)) :=
  (H.ent_gen uu xx yy G (fun n _ => oneB n)).mono_left fun n w ω =>
    le_of_eq (by simp only [oneB, Matrix.mul_one])

end Fam

end AnisotropicLocalLaws
